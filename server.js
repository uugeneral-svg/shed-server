/* ============================================================
 *  Shed — WebSocket game server
 *  Single-file Node.js server that holds authoritative game
 *  state per room (sigil), processes moves, and broadcasts
 *  per-player views to connected clients.
 *
 *  No broker. No P2P. No STUN/TURN. Just WebSockets.
 *
 *  Deploy to Render as a Web Service:
 *    Build Command:  npm install
 *    Start Command:  node server.js
 * ============================================================ */

const http = require('http');
const WebSocket = require('ws');

const PORT = process.env.PORT || 8080;
const ROOM_IDLE_MS = 30 * 60 * 1000; // reap empty rooms after 30 minutes
const HEARTBEAT_MS = 30 * 1000;      // ping every 30s

/* ============================================================
 *  CARD / ENGINE CONSTANTS — ported from shed.html
 * ============================================================ */
const SUITS = ['♠', '♥', '♣', '♦'];
const SUIT_INFO = {
  '♠': { allegiance: 'light', stance: 'attack' },
  '♣': { allegiance: 'light', stance: 'defence' },
  '♥': { allegiance: 'dark',  stance: 'attack' },
  '♦': { allegiance: 'dark',  stance: 'defence' },
  '★': { allegiance: 'joker', stance: 'joker' }
};
const RANKS = ['A','2','3','4','5','6','7','8','9','10','J','Q','K'];
const RANK_ORDER = { A:1, '2':2, '3':3, '4':4, '5':5, '6':6, '7':7, '8':8, '9':9, '10':10, J:11, Q:12, K:13, JOKER:14 };

function rankDisplay(r) { return r === 'JOKER' ? '★' : r; }
function fmtCard(c) { return `${rankDisplay(c.rank)}${c.suit}`; }
function fmtVal(v) { return v === 13.5 ? '13½' : v; }

function shuffle(arr) {
  for (let i = arr.length - 1; i > 0; i--) {
    const j = Math.floor(Math.random() * (i + 1));
    [arr[i], arr[j]] = [arr[j], arr[i]];
  }
  return arr;
}

function buildDeck(numDecks) {
  const cards = [];
  let id = 0;
  for (let d = 0; d < numDecks; d++) {
    for (const suit of SUITS) {
      for (const rank of RANKS) {
        cards.push({ id: `c${id++}`, rank, suit });
      }
    }
    cards.push({ id: `c${id++}`, rank: 'JOKER', suit: '★' });
    cards.push({ id: `c${id++}`, rank: 'JOKER', suit: '★' });
  }
  return shuffle(cards);
}

/* ============================================================
 *  GAME ENGINE — ported from shed.html
 * ============================================================ */
function newGame(players) {
  const numPlayers = players.length;
  const numDecks = numPlayers <= 6 ? 1 : 2;
  const deck = buildDeck(numDecks);

  const ps = players.map(p => ({
    id: p.id, name: p.name, connected: true,
    hand: [], faceUp: [], faceDown: [],
    handCap: 3,
    weeWooTokens: 0,
    deathcicles: 0,
    eliminated: false,
    setupReady: false
  }));

  for (let r = 0; r < 3; r++) for (const p of ps) p.faceDown.push(deck.pop());
  for (let r = 0; r < 3; r++) for (const p of ps) p.faceUp.push(deck.pop());
  for (let r = 0; r < 3; r++) for (const p of ps) p.hand.push(deck.pop());

  const first = Math.floor(Math.random() * numPlayers);

  return {
    players: ps,
    draw: deck,
    discard: [],
    burn: [],
    incin: [],
    direction: 1,
    current: first,
    phase: 'setup',
    winner: null,
    skipsPending: 0,
    pendingEight: null,
    nineChoice: null,
    extraMoves: 0,
    pendingThreeOfKindSwap: null,
    lastPlayed: [],
    settings: { numDecks },
    messages: [],
    finishedOrder: []
  };
}

function getActive(state) { return state.players[state.current]; }

function nextIndex(state, from = null, skip = 0) {
  let i = from == null ? state.current : from;
  let steps = 1 + skip;
  let guard = 0;
  while (steps > 0 && guard < 1000) {
    i = (i + state.direction + state.players.length) % state.players.length;
    if (!state.players[i].eliminated) steps--;
    guard++;
  }
  return i;
}

function activePlayerCount(state) {
  return state.players.filter(p => !p.eliminated).length;
}

function topVisible(state) {
  for (let i = state.discard.length - 1; i >= 0; i--) {
    const c = state.discard[i];
    if (c.rank === '7' && isMagical(state, i)) continue;
    return { card: c, index: i };
  }
  return null;
}

function isMagical(state, idx) {
  if (idx <= 0) return true;
  for (let j = idx - 1; j >= 0; j--) {
    const b = state.discard[j];
    if (b.rank === 'Q') return state.discard[idx].rank === 'Q';
    if (b.rank === '7') continue;
    return true;
  }
  return true;
}

// Ascension: exactly 3 cards with 3 consecutive natural values,
// one Ace allowed as wildcard (fills any value). No Jokers.
function isAscension(cards) {
  if (!cards || cards.length !== 3) return false;
  if (cards.some(c => c.rank === 'JOKER')) return false;
  const aceCount = cards.filter(c => c.rank === 'A').length;
  if (aceCount > 1) return false;
  const others = cards.filter(c => c.rank !== 'A');
  const vals = others.map(c => RANK_ORDER[c.rank]);
  for (let i = 0; i < vals.length; i++) {
    for (let j = i + 1; j < vals.length; j++) {
      if (vals[i] === vals[j]) return false;
    }
  }
  vals.sort((a, b) => a - b);
  if (aceCount === 0) {
    return vals.length === 3 && vals[1] === vals[0] + 1 && vals[2] === vals[1] + 1;
  }
  // With one Ace (wildcard), the two non-aces must be within 2 of each other
  if (vals.length !== 2) return false;
  const diff = vals[1] - vals[0];
  return diff === 1 || diff === 2;
}

function canPlay(state, cards) {
  if (!cards || cards.length === 0) return { ok: false, reason: 'No cards.' };
  const rank = cards[0].rank;
  const isAsc = isAscension(cards);
  if (!cards.every(c => c.rank === rank)) {
    const ranks = cards.map(c => c.rank).sort();
    if (cards.length === 2 && ranks.join(',') === '10,JOKER') {
      // Inferno
    } else if (isAsc) {
      // Ascension — mixed ranks allowed
    } else {
      return { ok: false, reason: 'All cards must share a rank (except a Ten+Joker Inferno or an Ascension).' };
    }
  }
  if (cards.length > 4 && !(rank === 'JOKER')) {
    return { ok: false, reason: 'Too many of the same rank.' };
  }
  const disc = state.discard;
  if (disc.length === 0) return { ok: true };
  const top = topVisible(state);
  if (top == null) return { ok: true };
  const tcard = top.card;
  const tMagical = isMagical(state, top.index);

  if (tcard.rank === 'Q' && tMagical) {
    if (isAsc) return { ok: true };
    if (cards[0].rank === 'Q' || cards[0].rank === 'K' || cards[0].rank === 'JOKER') return { ok: true };
    return { ok: false, reason: 'A magical Queen accepts only Queen, King, Joker, or an Ascension.' };
  }
  if (isAsc) return { ok: true };

  const playedRank = cards[0].rank;

  if (playedRank === '2') {
    if (tcard.rank === '5' && tMagical) {
      if (SUIT_INFO[tcard.suit].allegiance !== SUIT_INFO[cards[0].suit].allegiance) {
        return { ok: false, reason: 'A Two must match Allegiance of the Five beneath.' };
      }
    }
    if (tcard.rank === '9' && tMagical && state.nineChoice === 'higher') {
      return { ok: false, reason: 'The Nine calls "higher"; a Two will not do.' };
    }
    return { ok: true };
  }

  if (playedRank === '7') {
    if (tcard.rank === '5' && tMagical) {
      if (SUIT_INFO[tcard.suit].allegiance !== SUIT_INFO[cards[0].suit].allegiance) {
        return { ok: false, reason: 'A Seven still respects the Five’s Allegiance.' };
      }
    }
    return { ok: true };
  }

  if (tcard.rank === '5' && tMagical) {
    if (SUIT_INFO[tcard.suit].allegiance !== SUIT_INFO[cards[0].suit].allegiance) {
      return { ok: false, reason: 'Must match the Allegiance of the Five.' };
    }
  }
  if (tcard.rank === '4' && tMagical) {
    if (playedRank === 'Q' || playedRank === 'K') {
      return { ok: false, reason: 'Queens and Kings cannot be played upon a Four.' };
    }
  }
  if (tcard.rank === '9' && tMagical) {
    const v = magicValueOfTop(cards[0]);
    if (v == null) return { ok: true };
    if (state.nineChoice === 'higher') {
      if (v < 9) return { ok: false, reason: 'The Nine calls "higher".' };
      return { ok: true };
    } else if (state.nineChoice === 'lower') {
      if (v > 9) return { ok: false, reason: 'The Nine calls "lower".' };
      return { ok: true };
    }
  }

  const tVal = magicValueOfTop(tcard) ?? 0;
  const pVal = magicValueOfTop(cards[0]);
  if (pVal == null) return { ok: true };
  if (pVal < tVal) {
    return { ok: false, reason: `Too weak (${fmtVal(pVal)} < ${fmtVal(tVal)}).` };
  }
  return { ok: true };
}

function magicValueOfTop(card) {
  if (card.rank === 'A') return 13.5;
  if (card.rank === '2') return 0;
  if (card.rank === '7') return null;
  if (card.rank === 'JOKER') return 14;
  return RANK_ORDER[card.rank];
}

function applyPlay(state, playerIdx, cardIds) {
  const p = state.players[playerIdx];
  const events = [];
  const sourcePool = p.hand.length > 0
    ? 'hand'
    : (p.faceUp.length > 0 ? 'faceUp' : 'faceDown');
  const cards = [];
  const pool = p[sourcePool];
  for (const id of cardIds) {
    const idx = pool.findIndex(c => c.id === id);
    if (idx === -1) throw new Error(`Card ${id} not in ${sourcePool}`);
    cards.push(pool[idx]);
    pool.splice(idx, 1);
  }

  const firstCard = cards[0];
  const rank = firstCard.rank;

  // Snapshot discard BEFORE the newly-played cards so chain-triggered rules
  // only fire when a play actually *crosses* the threshold (prevents every
  // subsequent matching card from re-triggering the same rule).
  const prevDiscard = state.discard.slice();

  for (const c of cards) state.discard.push(c);
  state.lastPlayed = cards.map(c => c.id);

  events.push({ type: 'play', playerId: p.id, cards, source: sourcePool });
  state.nineChoice = null;

  const allTen = cards.every(c => c.rank === '10');
  const infernoJoker = (cards.length === 2 && cards.some(c => c.rank === '10') && cards.some(c => c.rank === 'JOKER'));
  const inferno = (allTen && cards.length === 4) || infernoJoker;
  let burned = false;

  function doBurn(reason) {
    const toBurn = state.discard.slice();
    state.discard = [];
    for (const c of toBurn) {
      if (c.rank === 'JOKER') state.incin.push(c);
      else state.burn.push(c);
    }
    shuffle(state.burn);
    events.push({ type: 'burn', reason, by: p.id, count: toBurn.length });
    burned = true;
  }

  const nullified = isPlayingUponMagicalQueen(state, cards);

  if (!nullified) {
    if (inferno) {
      doBurn('Inferno!');
      if (p.faceUp.length > 0) {
        for (const c of p.faceUp) state.burn.push(c);
        shuffle(state.burn);
        events.push({ type: 'event', text: `${p.name}'s Face Ups are Burnt by the Inferno.` });
        p.faceUp = [];
      } else if (p.faceDown.length > 0) {
        const flipped = p.faceDown.shift();
        p.faceUp.push(flipped);
        events.push({ type: 'event', text: `${p.name} flips a Face Down to Face Up.` });
      }
      state.extraMoves += 1;
    } else if (rank === 'JOKER') {
      doBurn('High Burn');
      state.extraMoves += 1;
    } else if (rank === '10') {
      doBurn('Low Burn');
      state.extraMoves += 1;
    }
  } else {
    if (rank === 'JOKER') events.push({ type: 'event', text: `The Joker fizzles against the Queen — no Burn.` });
  }

  if (!burned) {
    const fwb = detectFourWritBurn(state);
    if (fwb) {
      doBurn(`Four Writ Burn — ${fwb}!`);
      state.extraMoves += 1;
    }
  }

  // Chain-triggered rules: only fire when a play *crosses* the threshold.
  if (!burned) {
    const before = chainCountIn(prevDiscard, '6');
    const after = chainCountIn(state.discard, '6');
    if (before < 3 && after >= 3 && cards.some(c => c.rank === '6')) {
      events.push({ type: 'rule', text: `${p.name} invokes Hail Satan! — inspect the Burn Pile.` });
      state.pendingHailSatan = { playerId: p.id };
    }
  }
  if (!burned) {
    const before = chainCountIn(prevDiscard, '9');
    const after = chainCountIn(state.discard, '9');
    if (before < 3 && after >= 3 && cards.some(c => c.rank === '9')) {
      const top = state.discard.pop();
      state.burn.push(top);
      p.weeWooTokens += 1;
      events.push({ type: 'rule', text: `${p.name} triggers Wee-Woo — a token glows.` });
    }
  }
  if (!burned) {
    const before = chainCountIn(prevDiscard, '4');
    const after = chainCountIn(state.discard, '4');
    if (before < 3 && after >= 3 && cards.some(c => c.rank === '4')) {
      const top = state.discard.pop();
      state.burn.push(top);
      p.handCap += 1;
      events.push({ type: 'rule', text: `${p.name} triggers All For One — hand cap +1.` });
    }
  }
  if (!burned && !nullified) {
    const before = allegianceChainCountIn(prevDiscard, 'light');
    const after = allegianceChainCountIn(state.discard, 'light');
    if (before < 5 && after >= 5 && sameAllegiance(cards, 'light')) {
      events.push({ type: 'rule', text: `${p.name} whispers "I Expect You To Die".` });
      state.pendingIExpect = { playerId: p.id };
    }
  }
  if (!burned && !nullified) {
    const before = allegianceChainCountIn(prevDiscard, 'dark');
    const after = allegianceChainCountIn(state.discard, 'dark');
    if (before < 5 && after >= 5 && sameAllegiance(cards, 'dark')) {
      state.deathcicles = (state.deathcicles || 0) + 3;
      events.push({ type: 'rule', text: `Black Death spreads — 3 Deathcicles upon the pile.` });
    }
  }

  if (cards.length === 3 && cards.every(c => c.rank === rank) && !['JOKER'].includes(rank)) {
    state.pendingThreeOfKindSwap = { playerId: p.id };
    events.push({ type: 'rule', text: `${p.name} played Three of a Kind — a swap is granted.` });
  }

  if (!nullified) {
    if (rank === '3') {
      state.extraMoves += 1;
      events.push({ type: 'event', text: `${p.name} gains an additional move.` });
    } else if (rank === '8') {
      // Regardless of how many 8s were played in this move, auto-draw ONE card.
      let next = null;
      if (state.draw.length > 0) next = state.draw.pop();
      else if (state.burn.length > 0) {
        shuffle(state.burn);
        next = state.burn.pop();
      }
      if (next) {
        state.discard.push(next);
        events.push({ type: 'event', text: `The Eight draws a ${fmtCard(next)}.` });
        if (next.rank === '10' || next.rank === 'JOKER') {
          doBurn(next.rank === 'JOKER' ? 'Joker drawn by Eight' : 'Ten drawn by Eight');
          state.extraMoves += 1;
        } else if (next.rank === '2') {
          state.nineChoice = null;
        } else if (next.rank === '9') {
          state.pendingNineChoice = { playerId: p.id };
        }
      }
    } else if (rank === '9') {
      state.pendingNineChoice = { playerId: p.id };
    } else if (rank === 'J') {
      const n = cards.length;
      if (n === 1) state.direction *= -1;
      else if (n === 2) state.skipsPending += 1;
      else if (n === 3) state.direction *= -1;
    }
  }

  return events;
}

function isPlayingUponMagicalQueen(state, cardsJustPlayed) {
  const idx = state.discard.length - cardsJustPlayed.length - 1;
  if (idx < 0) return false;
  const below = state.discard[idx];
  if (!below) return false;
  if (below.rank !== 'Q') return false;
  if (cardsJustPlayed[0].rank === 'Q') return false;
  return true;
}

function detectChain(state, rank, n) {
  return chainCountIn(state.discard, rank) >= n;
}

// Counts same-rank chain at top of the given discard array (7s pass through).
function chainCountIn(discard, rank) {
  let count = 0;
  for (let i = discard.length - 1; i >= 0; i--) {
    const c = discard[i];
    if (c.rank === rank) count++;
    else if (c.rank === '7' && rank !== '7') continue;
    else break;
  }
  return count;
}

// Counts same-allegiance run at top of the given discard array.
function allegianceChainCountIn(discard, alleg) {
  let count = 0;
  for (let i = discard.length - 1; i >= 0; i--) {
    const c = discard[i];
    if (c.rank === 'JOKER') break;
    const a = SUIT_INFO[c.suit].allegiance;
    if (a === alleg) count++;
    else break;
  }
  return count;
}

function detectFourWritBurn(state) {
  let count = 0, tgtRank = null;
  for (let i = state.discard.length - 1; i >= 0; i--) {
    const c = state.discard[i];
    if (tgtRank === null) {
      if (c.rank === '7') continue;
      tgtRank = c.rank;
      count = 1;
    } else {
      if (c.rank === tgtRank) count++;
      else if (c.rank === '7' && tgtRank !== '7') continue;
      else break;
    }
    if (count >= 4) return tgtRank;
  }
  return null;
}

function detectAllegianceChain(state, alleg, n) {
  let count = 0;
  for (let i = state.discard.length - 1; i >= 0; i--) {
    const c = state.discard[i];
    if (c.rank === 'JOKER') break;
    const a = SUIT_INFO[c.suit].allegiance;
    if (a === alleg) count++;
    else break;
    if (count >= n) return true;
  }
  return count >= n;
}

function sameAllegiance(cards, alleg) {
  return cards.every(c => SUIT_INFO[c.suit].allegiance === alleg);
}

function doPickUp(state, playerIdx) {
  const p = state.players[playerIdx];
  const events = [];
  const picked = state.discard.slice();
  p.hand.push(...picked);
  state.discard = [];
  state.nineChoice = null;
  events.push({ type: 'pickup', playerId: p.id, count: picked.length });
  if (state.deathcicles) {
    p.deathcicles += state.deathcicles;
    state.deathcicles = 0;
    events.push({ type: 'event', text: `${p.name} receives the Deathcicles.` });
  }
  return events;
}

function endTurn(state) {
  const p = getActive(state);
  if (p.hand.length === 0 && p.faceUp.length === 0 && p.faceDown.length === 0) {
    state.finishedOrder.push(p.id);
    p.eliminated = true;
    if (activePlayerCount(state) <= 1) {
      state.phase = 'over';
      state.winner = state.finishedOrder[0];
      return;
    }
  }
  if (state.draw.length > 0 && p.hand.length < p.handCap) {
    while (state.draw.length > 0 && p.hand.length < p.handCap) {
      p.hand.push(state.draw.pop());
    }
  }
  let skip = state.skipsPending;
  state.skipsPending = 0;
  state.current = nextIndex(state, state.current, skip);
  state.extraMoves = 0;
  state.lastPlayed = [];
  state.nineChoice = null;
  state.pendingNineChoice = null;

  const np = getActive(state);
  state.deathcicleTurn = np.deathcicles > 0;
}

function playerView(state, playerId) {
  const players = state.players.map(p => ({
    id: p.id, name: p.name, connected: p.connected,
    eliminated: p.eliminated,
    faceUp: p.faceUp,
    faceDownCount: p.faceDown.length,
    handCount: p.hand.length,
    weeWooTokens: p.weeWooTokens,
    deathcicles: p.deathcicles,
    handCap: p.handCap,
    setupReady: p.setupReady,
    hand: p.id === playerId ? p.hand : null,
    faceDownIds: p.id === playerId ? p.faceDown.map(c => c.id) : null
  }));
  return {
    players,
    discardTop: state.discard.length > 0 ? state.discard.slice(-8) : [],
    discardCount: state.discard.length,
    drawCount: state.draw.length,
    burnCount: state.burn.length,
    incin: state.incin,
    direction: state.direction,
    current: state.current,
    phase: state.phase,
    winner: state.winner,
    nineChoice: state.nineChoice,
    pendingNineChoice: state.pendingNineChoice,
    pendingThreeOfKindSwap: state.pendingThreeOfKindSwap,
    pendingHailSatan: state.pendingHailSatan,
    pendingIExpect: state.pendingIExpect,
    skipsPending: state.skipsPending,
    extraMoves: state.extraMoves,
    deathcicles: state.deathcicles || 0,
    messages: state.messages.slice(-60),
    finishedOrder: state.finishedOrder,
    settings: state.settings,
    lastPlayed: state.lastPlayed
    // Note: the burn pile is NEVER sent to clients — Hail Satan uses a
    // blind random draw server-side, keeping the pile invisible to all.
  };
}

/* ============================================================
 *  ROOM MANAGEMENT
 * ============================================================ */
const rooms = new Map(); // sigil -> Room

function getRoom(sigil) {
  let r = rooms.get(sigil);
  if (!r) {
    r = {
      sigil,
      phase: 'lobby',          // 'lobby' | 'playing' | 'over'
      lobbyPlayers: [],        // [{id, name}]
      creatorId: null,         // first player to join the room
      state: null,             // game state once playing
      clients: new Map(),      // playerId -> ws
      lastActivity: Date.now()
    };
    rooms.set(sigil, r);
  }
  r.lastActivity = Date.now();
  return r;
}

function touchRoom(room) { room.lastActivity = Date.now(); }

// Reap empty/idle rooms
setInterval(() => {
  const now = Date.now();
  for (const [sigil, room] of rooms) {
    if (room.clients.size === 0 && (now - room.lastActivity) > ROOM_IDLE_MS) {
      rooms.delete(sigil);
      console.log(`[${new Date().toISOString()}] Reaped idle room ${sigil}`);
    }
  }
}, 60 * 1000);

function send(ws, obj) {
  if (ws && ws.readyState === WebSocket.OPEN) {
    ws.send(JSON.stringify(obj));
  }
}

function broadcast(room, obj) {
  const str = JSON.stringify(obj);
  for (const [, ws] of room.clients) {
    if (ws.readyState === WebSocket.OPEN) ws.send(str);
  }
}

function broadcastLobby(room) {
  for (const [pid, ws] of room.clients) {
    if (ws.readyState !== WebSocket.OPEN) continue;
    ws.send(JSON.stringify({
      t: 'lobby',
      players: room.lobbyPlayers,
      creatorId: room.creatorId,
      yourId: pid,
      sigil: room.sigil
    }));
  }
}

function broadcastState(room) {
  if (!room.state) return;
  for (const [pid, ws] of room.clients) {
    if (ws.readyState !== WebSocket.OPEN) continue;
    ws.send(JSON.stringify({ t: 'state', view: playerView(room.state, pid) }));
  }
}

function broadcastMessage(room, text, kind = 'info') {
  if (room.state) {
    room.state.messages.push({ text, kind, at: Date.now() });
    if (room.state.messages.length > 200) room.state.messages.shift();
  }
  broadcast(room, { t: 'event', text, kind });
}

function logEvent(room, ev) {
  if (ev.type === 'play') {
    const p = room.state.players.find(pp => pp.id === ev.playerId);
    broadcastMessage(room, `${p.name} plays ${ev.cards.map(fmtCard).join(' ')}`);
  } else if (ev.type === 'burn') {
    broadcastMessage(room, `🔥 ${ev.reason} (${ev.count} Writs burnt)`, 'burn');
  } else if (ev.type === 'pickup') {
    const p = room.state.players.find(pp => pp.id === ev.playerId);
    broadcastMessage(room, `${p.name} picks up ${ev.count} Writs.`);
  } else if (ev.type === 'rule') {
    broadcastMessage(room, ev.text, 'rule');
  } else if (ev.type === 'event') {
    broadcastMessage(room, ev.text);
  }
}

/* ============================================================
 *  MOVE PROCESSING — ported from shed.html processMoveOnHost
 * ============================================================ */
function processMove(room, pidx, msg) {
  const state = room.state;
  if (!state || state.phase !== 'playing') return;
  const isTheirTurn = state.current === pidx;

  try {
    if (msg.kind === 'play') {
      if (!isTheirTurn) return;
      if (state.pendingNineChoice) return;
      if (state.pendingThreeOfKindSwap) return;

      const p = state.players[pidx];
      const sourcePool = p.hand.length > 0 ? 'hand' : (p.faceUp.length > 0 ? 'faceUp' : 'faceDown');
      const pool = p[sourcePool];
      const cards = msg.cardIds.map(id => pool.find(c => c.id === id)).filter(Boolean);
      if (cards.length !== msg.cardIds.length) return;

      if (sourcePool === 'faceDown' && cards.length !== 1) {
        broadcastMessage(room, 'Only one Face Down may be flipped at a time.');
        return;
      }

      const check = canPlay(state, cards);
      if (!check.ok) {
        if (sourcePool === 'faceDown') {
          p.hand.push(...state.discard);
          p.hand.push(...cards);
          const idx = p.faceDown.findIndex(c => c.id === cards[0].id);
          if (idx !== -1) p.faceDown.splice(idx, 1);
          state.discard = [];
          broadcastMessage(room, `${p.name} flipped ${fmtCard(cards[0])} — illegal, must pick up.`, 'burn');
          endTurn(state);
          broadcastState(room);
          return;
        }
        broadcastMessage(room, `${p.name}: illegal move — ${check.reason}`, 'burn');
        return;
      }

      const events = applyPlay(state, pidx, msg.cardIds);
      for (const ev of events) logEvent(room, ev);

      if (state.winner) { broadcastState(room); return; }

      if (p.hand.length === 0 && p.faceUp.length === 0 && p.faceDown.length === 0) {
        if (!state.finishedOrder.includes(p.id)) {
          state.finishedOrder.push(p.id);
          p.eliminated = true;
          broadcastMessage(room, `${p.name} has shed every Writ — Victor!`, 'win');
        }
        if (activePlayerCount(state) <= 1) {
          state.phase = 'over';
          state.winner = state.finishedOrder[0];
          broadcastState(room);
          return;
        }
      }

      if (state.extraMoves > 0 && !state.pendingNineChoice && !state.pendingThreeOfKindSwap) {
        while (state.draw.length > 0 && p.hand.length < p.handCap) {
          p.hand.push(state.draw.pop());
        }
        state.extraMoves -= 1;
        broadcastState(room);
        return;
      }

      endTurn(state);
      broadcastState(room);
      return;
    }

    if (msg.kind === 'pickup') {
      if (!isTheirTurn) return;
      const events = doPickUp(state, pidx);
      for (const ev of events) logEvent(room, ev);
      endTurn(state);
      broadcastState(room);
      return;
    }

    if (msg.kind === 'nine') {
      if (!state.pendingNineChoice) return;
      if (state.pendingNineChoice.playerId !== state.players[pidx].id) return;
      state.nineChoice = msg.value;
      state.pendingNineChoice = null;
      broadcastMessage(room, `${state.players[pidx].name} calls "${msg.value}".`);
      if (state.extraMoves > 0) {
        state.extraMoves -= 1;
        broadcastState(room);
        return;
      }
      endTurn(state);
      broadcastState(room);
      return;
    }

    if (msg.kind === 'swap') {
      if (!state.pendingThreeOfKindSwap) return;
      if (state.pendingThreeOfKindSwap.playerId !== state.players[pidx].id) return;
      const me = state.players[pidx];
      const myIdx = me.faceUp.findIndex(c => c.id === msg.myFaceUpId);
      if (myIdx === -1) return;
      const myCard = me.faceUp[myIdx];
      if (msg.targetType === 'hand') {
        const ti = me.hand.findIndex(c => c.id === msg.targetId);
        if (ti === -1) return;
        const t = me.hand[ti];
        me.hand[ti] = myCard;
        me.faceUp[myIdx] = t;
      } else if (msg.targetType === 'opponentFaceUp') {
        const op = state.players.find(p => p.id === msg.targetPlayerId);
        if (!op) return;
        const oi = op.faceUp.findIndex(c => c.id === msg.targetId);
        if (oi === -1) return;
        const t = op.faceUp[oi];
        op.faceUp[oi] = myCard;
        me.faceUp[myIdx] = t;
      }
      state.pendingThreeOfKindSwap = null;
      broadcastMessage(room, `${me.name} concludes the Three of a Kind swap.`);
      if (state.extraMoves > 0) {
        state.extraMoves -= 1;
        broadcastState(room);
        return;
      }
      endTurn(state);
      broadcastState(room);
      return;
    }

    if (msg.kind === 'hailsatan') {
      if (!state.pendingHailSatan) return;
      if (state.pendingHailSatan.playerId !== state.players[pidx].id) return;
      const me = state.players[pidx];
      if (msg.pick === 'random' && state.burn.length > 0) {
        const idx = Math.floor(Math.random() * state.burn.length);
        me.hand.push(state.burn.splice(idx, 1)[0]);
        broadcastMessage(room, `${me.name} pulls a Writ from the ashes.`);
      } else if (msg.pick && msg.pick !== 'random') {
        const i = state.burn.findIndex(c => c.id === msg.pick);
        if (i !== -1) {
          me.hand.push(state.burn.splice(i, 1)[0]);
          broadcastMessage(room, `${me.name} takes a Writ from the Burn Pile.`);
        }
      } else {
        broadcastMessage(room, `${me.name} gazes into the flames and takes nothing.`);
      }
      state.pendingHailSatan = null;
      if (state.extraMoves > 0) {
        state.extraMoves -= 1;
        broadcastState(room);
        return;
      }
      endTurn(state);
      broadcastState(room);
      return;
    }

    if (msg.kind === 'iexpect') {
      if (!state.pendingIExpect) return;
      if (state.pendingIExpect.playerId !== state.players[pidx].id) return;
      const me = state.players[pidx];
      if (msg.handCardId && msg.targetPlayerId) {
        const hi = me.hand.findIndex(c => c.id === msg.handCardId);
        const target = state.players.find(p => p.id === msg.targetPlayerId);
        if (hi !== -1 && target) {
          target.faceDown.push(me.hand.splice(hi, 1)[0]);
          broadcastMessage(room, `${me.name} bestows a Writ upon ${target.name} — "I Expect You To Die".`, 'rule');
        }
      } else {
        broadcastMessage(room, `${me.name} resets the Allegiance chain.`);
      }
      state.pendingIExpect = null;
      if (state.extraMoves > 0) {
        state.extraMoves -= 1;
        broadcastState(room);
        return;
      }
      endTurn(state);
      broadcastState(room);
      return;
    }

    if (msg.kind === 'endturn') {
      if (!isTheirTurn) return;
      if (state.extraMoves > 0) {
        state.extraMoves = 0;
        endTurn(state);
        broadcastState(room);
      }
      return;
    }
  } catch (e) {
    console.error('Move error:', e);
  }
}

/* ============================================================
 *  HTTP + WS SERVER
 * ============================================================ */
const server = http.createServer((req, res) => {
  // CORS for static sites (Netlify) connecting cross-origin on WS upgrade
  res.setHeader('Access-Control-Allow-Origin', '*');
  if (req.url === '/health' || req.url === '/') {
    res.writeHead(200, { 'Content-Type': 'application/json' });
    res.end(JSON.stringify({
      ok: true,
      service: 'shed-server',
      rooms: rooms.size,
      uptime: process.uptime()
    }));
    return;
  }
  res.writeHead(404);
  res.end('Not found');
});

const wss = new WebSocket.Server({ server });

wss.on('connection', (ws, req) => {
  let playerId = null;
  let room = null;
  ws.isAlive = true;

  ws.on('pong', () => { ws.isAlive = true; });

  ws.on('message', (data) => {
    let msg;
    try { msg = JSON.parse(data.toString()); } catch (e) { return; }
    if (!msg || typeof msg !== 'object') return;

    // JOIN / CREATE ROOM
    if (msg.t === 'join') {
      const sigil = (msg.sigil || '').toString().trim().toLowerCase();
      const name = (msg.name || 'Adept').toString().slice(0, 24);
      if (!sigil) { send(ws, { t: 'error', code: 'no-sigil', msg: 'Room sigil required.' }); return; }

      room = getRoom(sigil);

      // Reconnect path: game already in progress, client knows its playerId
      if (room.phase === 'playing' && msg.playerId) {
        const p = room.state.players.find(pp => pp.id === msg.playerId);
        if (p) {
          // Kick any previous ws for this player
          const prev = room.clients.get(p.id);
          if (prev && prev !== ws && prev.readyState === WebSocket.OPEN) {
            try { prev.close(4000, 'replaced'); } catch (e) {}
          }
          playerId = p.id;
          p.connected = true;
          room.clients.set(playerId, ws);
          send(ws, { t: 'welcome', id: playerId, sigil: room.sigil, rejoined: true });
          send(ws, { t: 'start' });
          send(ws, { t: 'state', view: playerView(room.state, playerId) });
          broadcastState(room);
          return;
        }
      }

      if (room.phase !== 'lobby') {
        send(ws, { t: 'error', code: 'in-progress', msg: 'That chamber hath already begun battle.' });
        return;
      }

      // Fresh join to lobby
      playerId = 'p-' + Math.random().toString(36).slice(2, 8);
      room.lobbyPlayers.push({ id: playerId, name });
      if (!room.creatorId) room.creatorId = playerId;
      room.clients.set(playerId, ws);
      touchRoom(room);

      send(ws, { t: 'welcome', id: playerId, sigil: room.sigil, creatorId: room.creatorId });
      broadcastLobby(room);
      return;
    }

    if (!room || !playerId) return;

    // START GAME
    if (msg.t === 'start') {
      if (room.phase !== 'lobby') return;
      if (playerId !== room.creatorId) return;
      if (room.lobbyPlayers.length < 2) return;
      room.state = newGame(room.lobbyPlayers);
      room.state.phase = 'playing';
      room.phase = 'playing';
      touchRoom(room);
      broadcast(room, { t: 'start' });
      broadcastState(room);
      return;
    }

    // MOVE
    if (msg.t === 'move') {
      if (room.phase !== 'playing' || !room.state) return;
      const pidx = room.state.players.findIndex(p => p.id === playerId);
      if (pidx === -1) return;
      touchRoom(room);
      processMove(room, pidx, msg);
      return;
    }

    // CHANGE NAME in lobby
    if (msg.t === 'rename') {
      if (room.phase !== 'lobby') return;
      const p = room.lobbyPlayers.find(pp => pp.id === playerId);
      if (p) { p.name = (msg.name || p.name).toString().slice(0, 24); broadcastLobby(room); }
      return;
    }

    // PING
    if (msg.t === 'ping') {
      send(ws, { t: 'pong', at: Date.now() });
      return;
    }
  });

  ws.on('close', () => {
    if (!room || !playerId) return;
    // Only remove ws if it's still the active one
    if (room.clients.get(playerId) === ws) {
      room.clients.delete(playerId);
    }
    if (room.phase === 'lobby') {
      room.lobbyPlayers = room.lobbyPlayers.filter(p => p.id !== playerId);
      if (room.creatorId === playerId) {
        room.creatorId = room.lobbyPlayers[0]?.id || null;
      }
      broadcastLobby(room);
    } else if (room.state) {
      const p = room.state.players.find(pp => pp.id === playerId);
      if (p) p.connected = false;
      broadcastState(room);
    }
  });

  ws.on('error', (err) => {
    console.warn('WS error:', err.message);
  });
});

// Heartbeat to kill dead sockets
setInterval(() => {
  for (const ws of wss.clients) {
    if (ws.isAlive === false) { try { ws.terminate(); } catch (e) {} continue; }
    ws.isAlive = false;
    try { ws.ping(); } catch (e) {}
  }
}, HEARTBEAT_MS);

server.listen(PORT, () => {
  console.log(`[${new Date().toISOString()}] Shed WebSocket server listening on :${PORT}`);
});
