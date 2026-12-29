/* Math Memory app v2 (implements PLAN.md §4, §5, §7, §8, §13, §14).
 * Source of truth for scheduling = an append-only event log, merged across devices by union;
 * card states are recomputed from it. Depends on fsrs.js (window.FSRS) and MathJax (optional). */
{
'use strict';
const F = window.FSRS;
const LS_KEY = 'mm.v2';
const PILLARS = ['recall', 'connect', 'estimate'];
const PILLAR_NAME = { recall: 'Recall', connect: 'Connect', estimate: 'Estimate' };
const TYPE_NAME = { define: 'Definition', state: 'State it', cloze: 'Fill the gap', counter: 'Counterexample', trigger: 'Which tool?',
  invoke: 'Colleague says…', keymove: 'Key move', connect: 'Connection', leg: 'Hub leg', contrast: 'Contrast', reconstruct: 'Reconstruct',
  explain: 'Explain it', skeleton: 'Skeleton', estimate: 'Estimate', limit: 'Limit' };
// PLAN §4.4: seconds to first input
const THRESH = { define: 5, cloze: 5, state: 8, counter: 8, trigger: 10, invoke: 10, leg: 10, connect: 10, contrast: 12, estimate: 15, limit: 15, keymove: 20, skeleton: 20, explain: 20, reconstruct: Infinity };
const MODES = { normal: { name: 'Normal', max: 5 }, busy: { name: 'Busy', max: 2 }, vacation: { name: 'Vacation', max: 0 }, ret: { name: 'Return', max: 0 } };
const DEFAULTS = { maxNew: 5, factsNew: 10, retCore: 0.9, retWide: 0.85, maxInterval: 365, practice: 0, learnSteps: '10', relearnSteps: '10', rollover: 4, capAbs: 80, budget: 20, budgetMax: 30, anchor: '', zh: 1 };

/* ---------------- state ---------------- */
let D = null;
const byId = {}, noteById = {}, unitById = {}, probeById = {};
// META (last-writer-wins per key): settings, units {id:{read,at,u}}, flags {id:{text,at,u,done}}, rephrase {id:{text,u}}, mode {m,u,since}
let M = { settings: { ...DEFAULTS, u: 0 }, units: {}, flags: {}, rephrase: {}, mode: { m: 'normal', u: 0, since: 0 } };
// LOG: events by day key; event = {i, c, r, t, k, g, l (latency ms), du (duration ms), m (misses), a (answer), sc (scores)}
//   k: 'rev' review | 'known' triage-known | 'tri' triage seen (not known) | 'susp' | 'unsusp' | 'reset' | 'retire' | 'probe' | 'cold'
let L = {};
let ST = {};          // derived: card states
let MET = new Set(), PARK = {}, GATE = {};   // derived: notes already taught; notes set aside until a time; unit gates
const dirty = { meta: false, logs: new Set() };
let db = null, uid = null, base = null, sample = null, dictation = null, downloads = null;
const DEV = (() => { try { let d = localStorage.getItem('mm.dev'); if (!d) { d = Math.random().toString(36).slice(2, 8); localStorage.setItem('mm.dev', d); } return d; } catch (e) { return 'x' + Math.random().toString(36).slice(2, 6); } })();

const $ = (s, el = document) => el.querySelector(s);
const $$ = (s, el = document) => [...el.querySelectorAll(s)];
const esc = s => String(s ?? '').replace(/[&<>"']/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
const now = () => Date.now();
const steps = s => String(s).split(/[ ,]+/).map(Number).filter(x => x > 0);
const optFor = card => {
  const st = M.settings;
  return { retention: card && card.core === false ? +st.retWide : +st.retCore, maxInterval: +st.maxInterval,
    learnSteps: steps(st.learnSteps).length ? steps(st.learnSteps) : [10], relearnSteps: steps(st.relearnSteps), rollover: +st.rollover, id: card ? card.id : '' };
};
const ro = () => +M.settings.rollover;
const today = () => F.dayNumber(now(), ro());
const dayKey = n => new Date(n * F.DAY).toISOString().slice(0, 10);
const allEvents = () => Object.values(L).flat();

/* ---------------- text rendering ---------------- */
/* MathJax 3 cannot line-break inline math, so long formulas overflow a phone screen. A long inline formula is cut into
   pieces at top-level relations (=, \le, \approx, \Rightarrow, ...), and at top-level + and - if a piece is still long;
   the browser can then wrap between pieces. Never splits inside braces, \left...\right or \begin...\end. */
const REL = /^\\(?:le|ge|leq|geq|ne|neq|approx|sim|simeq|asymp|equiv|propto|to|Rightarrow|Leftarrow|iff|implies|mapsto|ll|gg)(?![A-Za-z])/;
function splitTex(tex, plus, deep) {
  const out = []; let depth = 0, lr = 0, env = 0, par = 0, start = 0, prev = '';
  for (let i = 0; i < tex.length; i++) {
    const ch = tex[i], top = () => depth === 0 && lr === 0 && env === 0 && (deep || par <= 0) && i > start;
    if (ch === '(' || ch === '[') par++; else if (ch === ')' || ch === ']') par--;
    if (ch === '\\') {
      const r = tex.slice(i), w = (/^\\([A-Za-z]+|.)/.exec(r) || ['\\'])[0];
      if (w === '\\left') lr++; else if (w === '\\right') lr--;
      else if (w === '\\begin') env++; else if (w === '\\end') env--;
      else if (!plus && REL.test(r) && top()) { out.push(tex.slice(start, i)); start = i; }
      i += w.length - 1; prev = 'x'; continue;
    }
    if (ch === '{') depth++; else if (ch === '}') depth--;
    else if (!plus && (ch === '=' || ch === '<' || ch === '>') && top()) { out.push(tex.slice(start, i)); start = i; }
    else if (plus && (ch === '+' || ch === '-') && top() && /[A-Za-z0-9)\]}|!'x]/.test(prev)) { out.push(tex.slice(start, i)); start = i; }
    if (!/\s/.test(ch)) prev = ch;
  }
  out.push(tex.slice(start));
  return out.filter(x => x.trim());
}
const mathPieces = tex => tex.length < 16 ? [tex] : splitTex(tex, false).flatMap(p => p.length > 26 ? splitTex(p, true) : [p])
  .flatMap(p => p.length > 40 ? splitTex(p, false, true).flatMap(q => q.length > 26 ? splitTex(q, true, true) : [q]) : [p]);
function md(src) {
  if (!src) return '';
  const parts = String(src).split(/(\$\$[\s\S]+?\$\$|\\\[[\s\S]+?\\\]|\$[^$\n]+?\$|\\\([\s\S]+?\\\))/g);
  // math becomes placeholders first, so **bold** and lists work across it
  const maths = [];
  let h = esc(parts.map((p, i) => {
    if (!(i % 2)) return p.replace(/`([^`]+)`/g, (_, c) => { maths.push('<code>' + esc(c) + '</code>'); return '\u0001' + (maths.length - 1) + '\u0002'; }).replace(/\u0002\n+(?=\u0001)/g, '\u0002\u0003');
    maths.push(p.startsWith('$$') || !p.startsWith('$') ? esc(p)
      : mathPieces(p.slice(1, -1)).map((x, j) => esc('$' + (j ? '{}' : '') + x + '$')).join('\u200b'));   // {} keeps TeX's spacing around the operator that starts each piece
    return '\u0001' + (maths.length - 1) + '\u0002';
  }).join(''));
  h = h.replace(/\*\*(.+?)\*\*/gs, '<b>$1</b>').replace(/(^|[^*])\*(?=\S)([^*\n]*[^*\s])\*/g, '$1<i>$2</i>');
  // small tables: | a | b | lines with a |---| line under the header
  h = h.replace(/(?:^|\n)((?: *\|.*\| *(?:\n|$)){2,})/g, (all, t) => {
    const rows = t.trim().split('\n').map(r => r.trim().slice(1, -1).split('|').map(x => x.trim()));
    if (!rows[1].every(x => /^:?-+:?$/.test(x))) return all;
    const tr = (r, k) => '<tr>' + r.map(x => `<${k}>${x.replace(/\u0001(\d+)\u0002/g, (_, i) => maths[i])}</${k}>`).join('') + '</tr>';
    maths.push(`<div class="tbl"><table>${tr(rows[0], 'th')}${rows.slice(2).map(r => tr(r, 'td')).join('')}</table></div>`);
    return '\n\u0001' + (maths.length - 1) + '\u0002\n';
  });
  h = h.replace(/\n\n+/g, '<br><br>').replace(/\n *[-*•] +/g, '<br>• ').replace(/\n *(?=\d{1,2}[.)] )/g, '<br>').replace(/^[-*] +/, '• ').replace(/<br>[-*] +/g, '<br>• ')
    .replace(/([\u3000-\u9fff\uff00-\uffef])\n *(?=[\u3000-\u9fff\uff00-\uffef])/g, '$1').replace(/\n/g, ' ');
  return h.replace(/\u0003/g, '<br>').replace(/\u0001(\d+)\u0002/g, (_, k) => maths[k]);
}
// Shrink a displayed formula (down to 72%) that is wider than the screen; hidden ones are fitted when their <details> opens.
function fitMath(el) {
  $$('mjx-container[display=true]', el).forEach(m => {
    if (m.clientWidth && m.scrollWidth > m.clientWidth + 1) m.style.fontSize = Math.max(72, Math.floor(100 * m.clientWidth / m.scrollWidth) - 1) + '%';
  });
}
document.addEventListener('toggle', e => { if (e.target.open) fitMath(e.target); }, true);
async function typeset(el) {
  const MJ = window.MathJax;
  if (!MJ || !MJ.typesetPromise) { setTimeout(() => { if (el.isConnected) typeset(el); }, 400); return; }
  try { MJ.typesetClear && MJ.typesetClear([el]); await MJ.typesetPromise([el]); fitMath(el); } catch (e) { console.warn('MathJax', e); }
}

/* ---------------- derived scheduler state (replay the log) ---------------- */
function rebuild() {
  ST = {}; MET = new Set(); PARK = {};
  for (const e of allEvents().sort((a, b) => a.t - b.t)) {
    if (e.k === 'meet') MET.add(e.c); else if (e.k === 'park') PARK[e.c] = e.t + PARK_DAYS * F.DAY; else if (e.k === 'unpark') delete PARK[e.c];
    else if ((e.k === 'rev' && e.g >= 2 || e.k === 'known') && byId[e.c]) MET.add(byId[e.c].note);
  }
  const evs = allEvents().filter(e => e.k !== 'probe' && e.k !== 'cold').sort((a, b) => a.t - b.t);
  for (const e of evs) {
    const card = byId[e.c];
    if (!card) continue;
    if ((e.r || 1) !== (card.rev || 1)) continue;          // content changed since: the card restarted (PLAN §11.1)
    let s = ST[e.c] || { ...F.newCard(), lapseT: [], seen: false };
    if (e.k === 'rev') {
      const wasReview = s.state === 'review';
      const n = F.review(s, e.g, e.t, optFor(card));
      n.lapseT = s.lapseT.slice(); n.susp = s.susp; n.leech = s.leech; n.retired = s.retired; n.seen = true; n.ok = s.ok || e.g >= 2;
      n.lats = (s.lats || []).concat(wasReview && e.g >= 2 && e.l ? [e.l] : []).slice(-3);
      if (wasReview && e.g === 1) {
        n.lapseT.push(e.t);
        const recent = n.lapseT.filter(t => t > e.t - 60 * F.DAY).length;
        if (n.lapseT.length >= 4 || recent >= 3) { n.susp = true; n.leech = true; }   // PLAN §11.2
      }
      s = n;
    } else if (e.k === 'known') {
      const sDays = card.core === false ? 60 : 30;
      s = { ...F.newCard(), state: 'review', s: sDays, d: 3, last: e.t, reps: 1, due: F.dayStart(F.dayNumber(e.t, ro()) + sDays, ro()), lapseT: [], seen: true, known: true, ok: true };
    } else if (e.k === 'tri') { s.seen = true; s.tri = true; }
    else if (e.k === 'susp') { s.susp = true; }
    else if (e.k === 'unsusp') { s.susp = false; s.leech = false; s.lapseT = []; }
    else if (e.k === 'reset') { s = { ...F.newCard(), lapseT: [], seen: false }; }
    else if (e.k === 'retire') { s.retired = true; }
    ST[e.c] = s;
  }
  refreshGate();
}
/* Teach before test. A card is held back while (a) its note is set aside ("Too hard for now"), (b) it is level 3 and the easier
   cards of its deck are not mostly learned, or (c) it is in a roadmap unit whose "first" units are released but barely started,
   or not released at all. A card answered correctly once is never held by (b) or (c). */
const PARK_DAYS = 21;
function refreshGate() {
  GATE = {};
  if (!D) return;
  const tot = {}, got = {};
  for (const c of D.cards) if ((c.lvl || 2) < 3 && wanted(c)) { tot[c.unit] = (tot[c.unit] || 0) + 1; const x = ST[c.id]; if (x && x.state !== 'new') got[c.unit] = (got[c.unit] || 0) + 1; }
  for (const u of D.units) GATE[u.id] = { prog: tot[u.id] ? (got[u.id] || 0) / tot[u.id] : 1 };
  for (const u of D.units) GATE[u.id].wait = u.track === 'facts' || M.units[u.id]?.force ? [] : (u.first || []).filter(f => GATE[f] && GATE[f].prog < 0.6);
}
const parked = note => (PARK[note] || 0) > now();
function held(c) {
  if (parked(c.note)) return true;
  if (ST[c.id]?.ok) return false;
  const g = GATE[c.unit]; if (!g) return false;
  return (c.lvl === 3 && g.prog < 0.7) || g.wait.length > 0;
}
const needsLesson = c => !!noteById[c.note]?.plain && !MET.has(c.note);
const stateOf = id => ST[id] || null;
/* Facts stacks serve formula cards only: PDFs, theorems, identities, table values. Practice cards (c.x) join when Settings says so. */
const wanted = c => !c.x || !!+M.settings.practice || !isNew(c.id);
const isNew = id => !ST[id] || ST[id].state === 'new';
const active = id => { const s = ST[id]; return !(s && (s.susp || s.retired)); };

/* ---------------- persistence ---------------- */
function saveLocal() {
  try { localStorage.setItem(LS_KEY, JSON.stringify({ M, L, dirty: { meta: dirty.meta, logs: [...dirty.logs] } })); } catch (e) { /* full or unavailable */ }
}
function loadLocal() {
  try {
    const o = JSON.parse(localStorage.getItem(LS_KEY) || 'null');
    if (!o) return;
    M = { ...M, ...o.M }; M.settings = { ...DEFAULTS, ...(o.M?.settings || {}) };
    L = o.L || {};
    dirty.meta = !!o.dirty?.meta; (o.dirty?.logs || []).forEach(k => dirty.logs.add(k));
  } catch (e) { /* ignore */ }
}
function logEvent(e) {
  e.i = DEV + '-' + e.t + '-' + Math.random().toString(36).slice(2, 5);
  const k = dayKey(F.dayNumber(e.t, ro()));
  (L[k] = L[k] || []).push(e);
  markDirty('logs', k);
  return e;
}
function unlogEvent(e) {
  for (const [k, arr] of Object.entries(L)) {
    const j = arr.findIndex(x => x.i === e.i);
    if (j >= 0) { arr.splice(j, 1); markDirty('logs', k); return; }
  }
}
function mergeDay(k, rows) {
  const mine = L[k] || [];
  const ids = new Set(mine.map(e => e.i));
  let added = 0;
  for (const e of rows || []) if (e && e.i && !ids.has(e.i)) { mine.push(e); added++; }
  L[k] = mine;
  // if the server copy lacks some of ours, rewrite it
  const theirs = new Set((rows || []).map(e => e && e.i));
  if (mine.some(e => !theirs.has(e.i))) dirty.logs.add(k);
  return added;
}
function mergeMeta(m) {
  if (!m) return false;
  let ch = false;
  for (const k of ['units', 'flags', 'rephrase']) for (const [id, v] of Object.entries(m[k] || {})) {
    if (!M[k][id] || (v.u || 0) > (M[k][id].u || 0)) { M[k][id] = v; ch = true; }
  }
  if (m.settings && (m.settings.u || 0) > (M.settings.u || 0)) { M.settings = { ...DEFAULTS, ...m.settings }; ch = true; }
  if (m.mode && (m.mode.u || 0) > (M.mode.u || 0)) { M.mode = m.mode; ch = true; }
  return ch;
}
let flushTimer = null, flushing = false;
function markDirty(kind, key) {
  if (kind === 'meta') dirty.meta = true; else dirty.logs.add(key);
  saveLocal();
  clearTimeout(flushTimer); flushTimer = setTimeout(flush, 1200);
}
function setSync(state, text) {
  const d = $('#syncDot'); if (d) d.className = 'dot ' + ({ ok: 'ok', busy: 'busy', off: 'off' }[state] || '');
  const t = $('#syncText'); if (t) t.textContent = text;
}
async function flush() {
  if (!base || flushing || (!dirty.meta && !dirty.logs.size)) return;
  flushing = true; setSync('busy', 'Saving…');
  try {
    if (dirty.meta) { dirty.meta = false; await base.collection('meta').doc('main').set(JSON.parse(JSON.stringify(M))); }
    for (const k of [...dirty.logs]) { dirty.logs.delete(k); await base.collection('log').doc(k).set({ d: k, e: L[k] || [] }); }
    saveLocal(); setSync('ok', 'Synced');
  } catch (e) {
    console.warn('sync', e); dirty.meta = true;
    setSync('off', e?.code === 'quota_exceeded' ? 'Sync storage full' : 'Offline · saved here');
    setTimeout(flush, 20000 + Math.random() * 10000);
  } finally { flushing = false; }
  if (dirty.meta || dirty.logs.size) { clearTimeout(flushTimer); flushTimer = setTimeout(flush, 1500); }
}
document.addEventListener('visibilitychange', () => { if (document.visibilityState === 'hidden') flush(); });

/* The stand-alone version (build_offline.py): no account and no sync; a service worker keeps the whole app on the phone. */
async function goOffline() {
  if (!('serviceWorker' in navigator)) { setSync('off', 'Needs internet here'); return; }
  try {
    const had = !!navigator.serviceWorker.controller;
    if (!had) setSync('busy', 'Saving for offline…');
    const reg = navigator.serviceWorker.register('sw.js', { updateViaCache: 'none' }).catch(e => { if (!had) { console.warn('sw', e); setSync('off', 'Not saved for offline yet'); } });
    if (had) {                             // a new version has been saved: show it now, but never in the middle of a session
      let fresh = false, last = now();
      const swap = () => { if (fresh && !session && !$('.modal')) { fresh = false; flush(); location.reload(); } };
      navigator.serviceWorker.addEventListener('controllerchange', () => { fresh = true; swap(); });
      window.addEventListener('hashchange', () => setTimeout(swap, 0));
      document.addEventListener('visibilitychange', () => {
        if (document.visibilityState !== 'visible') return;
        swap();                            // a home-screen app can stay open for days, so look again when it comes back
        if (now() - last > 3600e3) { last = now(); reg.then(r => r?.update()).catch(() => {}); }
      });
    }
    if (!had) {
      const late = setTimeout(() => setSync('off', 'Not saved for offline yet'), 120000);
      await navigator.serviceWorker.ready; clearTimeout(late);
      toast('Saved. This now works without internet.');
    }
    setSync('ok', 'Works offline');
    if (navigator.storage?.persist) navigator.storage.persist().catch(() => {});
  } catch (e) { console.warn('offline', e); setSync('off', 'Not saved for offline yet'); }
}
async function connect() {
  if (window.OFFLINE_APP) return goOffline();
  if (!window.claude || !window.claude.use) { setSync('', 'This device only'); return; }
  try {
    const [dbNs, user] = await Promise.all([window.claude.use('db'), window.claude.use('user')]);
    [sample, dictation, downloads] = await Promise.all(['sample', 'dictation', 'downloads'].map(n => window.claude.use(n).catch(() => null)));
    uid = user ? await user.id() : null;
    if (!dbNs || !uid) { setSync('', 'This device only'); render(); return; }
    db = dbNs; base = db.doc('data/users/' + uid + '/srs');
    setSync('busy', 'Syncing…');
    const timer = setTimeout(() => setSync('off', 'Can’t reach sync yet'), 10000);
    const [meta, logs] = await Promise.all([base.collection('meta').doc('main').get(), base.collection('log').orderBy('d', 'desc').limit(1000).get()]);
    clearTimeout(timer);
    let ch = meta.exists && mergeMeta(meta.data());
    logs.docs.forEach(d => { if (mergeDay(d.id, d.data()?.e)) ch = true; });
    const server = new Set(logs.docs.map(d => d.id));
    Object.keys(L).forEach(k => { if (!server.has(k)) dirty.logs.add(k); });
    dirty.meta = true; saveLocal(); setSync('ok', 'Synced');
    if (ch) { rebuild(); if (!session) render(); }
    flush();
    base.collection('log').orderBy('d', 'desc').limit(3).onSnapshot(snap => {
      let n = 0; snap.docChanges().forEach(c => { if (c.type !== 'removed') n += mergeDay(c.doc.id, c.doc.data()?.e); });
      if (n) { saveLocal(); rebuild(); if (!session) render(); }
      if (dirty.logs.size) markDirty('logs', [...dirty.logs][0]);
    }, e => console.warn('log listener', e));
    base.collection('meta').doc('main').onSnapshot(s => { if (s.exists && mergeMeta(s.data())) { saveLocal(); if (!session) render(); } }, e => console.warn('meta listener', e));
  } catch (e) { console.warn('connect', e); setSync('', 'This device only'); }
}

/* ---------------- history helpers ---------------- */
function dayEvents(n) { return L[dayKey(n)] || []; }
function reviewsOnDay(n) { return dayEvents(n).filter(e => e.k === 'rev'); }
function firstDay() { const ks = Object.keys(L).filter(k => L[k].length).sort(); return ks.length ? Math.round(Date.parse(ks[0]) / F.DAY) : today(); }
function mean30() {
  const t = today(), start = Math.max(firstDay(), t - 30);
  const days = Math.max(1, t - start); let n = 0;
  for (let d = start; d < t; d++) n += reviewsOnDay(d).length;
  return { mean: n / days, days: t - start };
}
function medianSecs(type) {
  const xs = allEvents().filter(e => e.k === 'rev' && e.du && byId[e.c]?.type === type).slice(-60).map(e => e.du / 1000).sort((a, b) => a - b);
  if (xs.length < 5) return ({ estimate: 35, limit: 30, keymove: 40, skeleton: 40, contrast: 35, state: 20, reconstruct: 60 })[type] || 20;
  return Math.min(120, xs[Math.floor(xs.length / 2)]);
}
function lastActive() { const ks = Object.keys(L).filter(k => L[k].some(e => e.k === 'rev')).sort(); return ks.length ? Math.round(Date.parse(ks[ks.length - 1]) / F.DAY) : null; }

/* ---------------- modes, caps, governor (PLAN §7) ---------------- */
function mode() {
  const la = lastActive();
  if (M.mode.m !== 'vacation' && la !== null && today() - la > 4 && M.mode.m !== 'ret') { M.mode = { m: 'ret', u: now(), since: today() }; markDirty('meta'); }
  if (M.mode.m === 'ret' && dueReviews().length <= reviewCap()) { M.mode = { m: 'normal', u: now(), since: today() }; markDirty('meta'); }
  return M.mode.m;
}
function reviewCap() {
  const { mean, days } = mean30();
  let cap = days >= 7 ? Math.min(+M.settings.capAbs, Math.max(20, Math.ceil(1.5 * mean))) : +M.settings.capAbs;
  if (M.mode.m === 'ret') cap = Math.max(20, Math.ceil(dueReviews().length / 7));
  return cap;
}
function dueReviews() {
  const t = today();
  return D.cards.filter(c => { const s = ST[c.id]; return s && active(c.id) && !held(c) && s.state === 'review' && F.dayNumber(s.due, ro()) <= t; });
}
function dueLearning(ahead = 0) {
  const lim = now() + ahead;
  return D.cards.filter(c => { const s = ST[c.id]; return s && active(c.id) && !held(c) && (s.state === 'learning' || s.state === 'relearning') && s.due <= lim; });
}
const unitOpen = u => !!M.units[u]?.read;
/* Facts zone: decks with track: facts hold fixed-answer course facts. No baseline, triage or reading; one current stack at a time.
   Their new cards have their own daily quota (Settings), outside the roadmap governor; their reviews mix into Today. */
const isFacts = c => !!c && unitById[c.unit]?.track === 'facts';
const factsUnits = () => D.units.filter(u => u.track === 'facts');
/* Facts go one stack at a time: new facts come only from the current stack. Earlier stacks just come back for review. */
const stackLeft = u => D.cards.filter(c => c.unit === u.id && wanted(c) && isNew(c.id) && active(c.id) && !parked(c.note)).length;
function currentStack() {
  const set = unitById[M.settings.stack];
  if (set && unitOpen(set.id)) return set;
  const on = factsUnits().filter(u => unitOpen(u.id)).sort((a, b) => (M.units[b.id].at || 0) - (M.units[a.id].at || 0));
  return on.find(u => stackLeft(u)) || on[0] || null;
}
let bonus = { day: 0, n: 0 };      // "Learn 5 more" after today's share is done
function newPool(facts = false) {
  const ui = new Map(D.units.map((u, i) => [u.id, i]));        // roadmap order, then easy cards first
  const pool = D.cards.filter(c => unitOpen(c.unit) && isNew(c.id) && active(c.id) && !held(c) && isFacts(c) === facts && wanted(c))
    .sort((a, b) => ui.get(a.unit) - ui.get(b.unit) || (a.lvl || 2) - (b.lvl || 2) || a.order - b.order);
  if (!facts) return pool;
  const cur = currentStack();
  return pool.filter(c => c.unit === cur?.id);
}
function newIntroducedToday(facts = false) { return reviewsOnDay(today()).filter(e => e.first && byId[e.c] && isFacts(byId[e.c]) === facts).length; }
function factsQuota() {
  const md = mode(), base = md === 'normal' || md === 'busy' ? +M.settings.factsNew : 0, limit = bonus.day === today() ? Math.max(base, bonus.n) : base;
  return Math.max(0, limit - newIntroducedToday(true));
}
let govCache = { key: '', val: null };
function governor() {
  const key = allEvents().length + ':' + today() + ':' + newPool().length;
  if (govCache.key === key) return govCache.val;
  const H = 90, secs = {};
  const cost = c => secs[c.type] ?? (secs[c.type] = medianSecs(c.type));
  const base = new Array(H).fill(0);
  const t0 = today();
  for (const c of D.cards) {                         // existing cards, assuming successful reviews
    let s = ST[c.id]; if (!s || s.state === 'new' || !active(c.id)) continue;
    const o = optFor(c); let guard = 0;
    while (guard++ < 40) {
      const d = Math.max(0, F.dayNumber(s.due, ro()) - t0); if (d >= H) break;
      base[d] += cost(c) / 60 / o.retention;          // lapses inflate cost ~1/R
      s = F.review(s, 3, Math.max(s.due, F.dayStart(t0 + d, ro()) + 3600e3), o);
    }
  }
  // one "average" new card's minutes on each day after introduction
  const avgCost = D.cards.reduce((a, c) => a + cost(c), 0) / Math.max(1, D.cards.length) / 60;
  const profile = new Array(H).fill(0);
  { let s = F.review(F.newCard(), 3, F.dayStart(t0, ro()) + 3600e3, optFor(null)); profile[0] += avgCost * 1.6; let g = 0;
    while (g++ < 30) { const d = F.dayNumber(s.due, ro()) - t0; if (d >= H) break; profile[d] += avgCost / 0.9; s = F.review(s, 3, s.due + 3600e3, optFor(null)); } }
  const pool = newPool().length;
  const sim = n => { const m = base.slice(); let left = pool; for (let d = 0; d < H && left > 0; d++) { const k = Math.min(n, left); left -= k; for (let j = 0; d + j < H; j++) m[d + j] += k * profile[j]; } return m; };
  let allowed = 0, best = sim(0);
  for (let n = 1; n <= 8; n++) {
    const m = sim(n); const avg = m.reduce((a, b) => a + b, 0) / H;
    if (avg <= +M.settings.budget && Math.max(...m) <= +M.settings.budgetMax) { allowed = n; best = m; } else break;
  }
  govCache = { key, val: { allowed, forecast: best, base, sim } };
  return govCache.val;
}
function newQuota() {
  const md = mode();
  let q = Math.min(MODES[md].max, +M.settings.maxNew, governor().allowed);
  const { mean, days } = mean30();
  if (days >= 14 && dueReviews().length > 1.5 * mean) q = 0;                      // PLAN §7.2 automatic pause
  return Math.max(0, q - newIntroducedToday());
}
function pausedReason() {
  const md = mode();
  if (md !== 'normal' && md !== 'busy') return MODES[md].name + ' mode: no new cards.';
  const { mean, days } = mean30();
  if (days >= 14 && dueReviews().length > 1.5 * mean) return 'New cards paused: today’s due count is above 1.5× your usual. They resume by themselves.';
  if (governor().allowed === 0 && newPool().length) return 'New cards paused: the 90-day forecast is at your time budget.';
  return '';
}

/* ---------------- queue ---------------- */
function shuffle(a) { for (let i = a.length - 1; i > 0; i--) { const j = Math.floor(Math.random() * (i + 1)); [a[i], a[j]] = [a[j], a[i]]; } return a; }
function atRiskOrder(cards) {                     // PLAN §7.4: core first, then retrievability descending, ties lower stability
  const t = now();
  return cards.map(c => { const s = ST[c.id]; return { c, core: c.core !== false ? 0 : 1, r: F.retrievability((t - s.last) / F.DAY, s.s), s: s.s }; })
    .sort((a, b) => a.core - b.core || b.r - a.r || a.s - b.s).map(x => x.c);
}
function buildQueue(floor = false, only = null) {          // only: {unit?} restricts to the Facts zone (or one facts deck)
  const usedNotes = new Set(reviewsOnDay(today()).map(e => byId[e.c]?.note));
  const inOnly = c => !only || (isFacts(c) && (!only.unit || c.unit === only.unit));
  const due = dueReviews().filter(inOnly);
  const cap = floor ? 10 : Math.max(0, reviewCap() - reviewsOnDay(today()).filter(e => !e.first && e.ls === 'review').length);
  let rev = due.length > cap ? atRiskOrder(due).slice(0, cap) : due.slice();
  rev = shuffle(rev).filter(c => { if (usedNotes.has(c.note)) return false; usedNotes.add(c.note); return true; });
  const fresh = [];
  const take = (pool, quota) => { let k = 0; for (const c of pool) { if (k >= quota) break; if (usedNotes.has(c.note)) continue; usedNotes.add(c.note); fresh.push(c); k++; } };
  if (!floor) { if (!only) take(newPool(), newQuota()); take(newPool(true).filter(inOnly), factsQuota()); }
  const q = []; const gap = fresh.length ? Math.max(1, Math.floor(rev.length / (fresh.length + 1))) : 0; let fi = 0;
  rev.forEach((c, i) => { q.push(c); if (gap && (i + 1) % gap === 0 && fi < fresh.length) q.push(fresh[fi++]); });
  while (fi < fresh.length) q.push(fresh[fi++]);
  return q;
}
function estMinutes(q) { return Math.round(q.reduce((a, c) => a + medianSecs(c.type) * (isNew(c.id) ? (needsLesson(c) ? 3 : 1.6) : 1), 0) / 60); }

/* ---------------- sessions ---------------- */
// session.kind: 'review' | 'floor' | 'triage' | 'test'
let session = null;
function newSession(kind, queue, extra = {}) {
  session = { kind, queue, i: 0, phase: 'front', t0: now(), lat: 0, answer: '', misses: new Set(), got: new Set(), undo: [], done: 0, res: [], ...extra };
  if (session.intro) session.phase = 'intro';
  location.hash = '#review'; render();
}
const REVIEW_INTRO = { title: 'How it works', lines: [
    '<b>Learn.</b> Each new idea is explained first.',
    '<b>Try.</b> A moment later you get a question. Answer before you look.',
    '<b>Be honest.</b> Compare with the answer and say what you got. What you miss comes back in 10 minutes.'], btn: 'Start' };
function startReview(floor) {
  const q = buildQueue(floor);
  q.unshift(...dueLearning().filter(c => !q.includes(c)));
  const firstEver = !allEvents().some(e => e.k === 'rev');
  newSession(floor ? 'floor' : 'review', q, firstEver ? { intro: REVIEW_INTRO } : {});
}
function current() {
  if (!session) return null;
  if (session.kind === 'review' || session.kind === 'floor') {
    if (session.phase === 'front' && !session.lat) {
      const rest = session.queue.slice(session.i);
      const ready = dueLearning().filter(c => !rest.includes(c)).sort((a, b) => ST[a.id].due - ST[b.id].due);
      if (ready.length) session.queue.splice(session.i, 0, ready[0]);
    }
  }
  return session.queue[session.i] || null;
}
function markInput() { if (session && !session.lat) session.lat = now() - session.t0; }
function computedGrade(c) {
  const core = c.back.some((b, i) => !b.d && session.misses.has(i));
  if (core) return 1;
  const detail = c.back.some((b, i) => b.d && session.misses.has(i));
  const s = ST[c.id];
  const slow = s && s.state === 'review' && session.lat > (THRESH[c.type] ?? 15) * 1000;
  return detail || slow ? 2 : 3;
}
function reveal() {
  if (!session || session.phase !== 'front') return;
  markInput(); session.phase = 'back'; session.grade = null; window.scrollTo(0, 0); render();
}
function dontKnow() {
  if (!session || session.phase !== 'front') return;
  markInput(); session.dk = true;
  if (session.kind !== 'probe') { const c = current(); session.misses = new Set(c.back.map((b, i) => i)); }
  else session.scores = session.queue[session.i].rubric.map(() => 0);
  reveal();
}
const slowStart = c => session.lat > (THRESH[c.type] ?? 15) * 1000;
// triage: known only if every line was right and the answer started within the time limit (or the user overrode)
function triKnown(c) { return session.triOverride !== undefined ? session.triOverride : computedGrade(c) === 3 && !slowStart(c) && !session.dk; }
function gradeWhy(c, g) {
  if (session.dk) return 'You didn’t know it';
  if (g === 1) return 'You missed a core line';
  if (c.back.some((b, i) => b.d && session.misses.has(i))) return 'You missed a detail';
  const s = ST[c.id];
  if ((session.kind === 'triage' || (s && s.state === 'review')) && slowStart(c)) return `Started after ${Math.round(session.lat / 1000)} s (limit ${THRESH[c.type]} s)`;
  return 'Every line right';
}
function commitAndNext(gOverride) {
  const c = current(); if (!c || session.phase !== 'back') return;
  const t = now(), g = gOverride || computedGrade(c);
  const base = { c: c.id, r: c.rev || 1, t, l: session.lat, du: Math.min(t - session.t0, 600000), m: [...session.misses], a: session.answer.slice(0, 400) };
  let ev = null;
  if (session.kind === 'triage') {
    const known = triKnown(c);
    ev = logEvent({ ...base, k: known ? 'known' : 'tri', g: known ? 3 : computedGrade(c) });
    session.res.push(known ? 1 : 0);
  } else if (session.kind === 'test') {
    ev = logEvent({ ...base, k: 'cold', g }); session.res.push(g >= 2 ? 1 : 0);
  } else {
    const s = ST[c.id];
    ev = logEvent({ ...base, k: 'rev', g, first: !s || s.state === 'new' ? 1 : 0, ls: s ? s.state : 'new' });
  }
  session.undo.push({ ev, i: session.i });
  rebuild();
  session.i++; session.done++;
  Object.assign(session, { phase: 'front', t0: now(), lat: 0, answer: '', misses: new Set(), got: new Set(), grade: null, ai: null, dk: false, triOverride: undefined });
  render();
}
function undo() {
  if (!session || !session.undo.length) return;
  const u = session.undo.pop(); unlogEvent(u.ev); rebuild();
  if (session.res.length) session.res.pop();
  session.i = u.i; session.done = Math.max(0, session.done - 1);
  Object.assign(session, { phase: 'front', t0: now(), lat: 0, answer: '', misses: new Set(), got: new Set(), ai: null, dk: false, triOverride: undefined, grade: null, scores: [] });
  render();
}
function endSession() {
  if (session && session.kind === 'test' && session.res.length) toast(`Monthly test, cards: ${session.res.filter(Boolean).length}/${session.res.length} recalled cold.`);
  if (session && session.kind === 'triage' && current()) toast(`Paused after ${session.done} card${session.done === 1 ? '' : 's'}. Continue any time from Learn.`);
  if (session && session.kind === 'probe' && session.label === 'Baseline' && session.queue[session.i]) toast('Paused. Continue any time from Learn.');
  session = null; location.hash = M.lastView === '#review' ? '#today' : (M.lastView || '#today'); render();
}

/* ---------------- probes (PLAN §4.2, §13.2) ---------------- */
function probeDone(id) { return allEvents().some(e => e.k === 'probe' && e.c === id); }
function probeEvents(kind) { return allEvents().filter(e => e.k === 'probe' && probeById[e.c] && (!kind || probeById[e.c].kind === kind)); }
function dailyProbe() {
  const openUnits = D.units.filter(u => unitOpen(u.id)).map(u => u.id);
  const pool = (D.probes || []).filter(p => p.kind === 'daily' && openUnits.includes(p.unit) && GATE[p.unit]?.prog >= 0.7 && !probeDone(p.id));
  if (!pool.length) return null;
  if (probeEvents('daily').some(e => F.dayNumber(e.t, ro()) === today())) return null;
  return pool[today() % pool.length];
}
function transferDue() {
  return (D.probes || []).filter(p => {
    if (p.kind !== 'transfer' || !unitOpen(p.unit) || !(GATE[p.unit]?.prog >= 0.7)) return false;
    const opened = F.dayNumber(M.units[p.unit].at, ro());
    const n = probeEvents().filter(e => e.c === p.id).length;
    const offsets = [30, 91, 182];
    return n < offsets.length && today() - opened >= offsets[n];
  });
}
function startProbe(p, kindLabel) {
  const intro = kindLabel === 'Cold probe' ? { title: 'Today’s cold probe', lines: [
    'One question you have never seen, built from cards you already know. It measures whether you can <b>use</b> the math, not just recall it.',
    'Write a few lines (2–3 min), or tap <b>Don’t know</b>. Then compare with the model answer and score each line: Missed, Partly or Got it.',
    'It never changes your review schedule.'] } : kindLabel === 'Transfer probe' ? { title: 'Transfer probes', lines: [
    'Unseen questions on a unit you released a while ago. Same drill: answer, compare, score each line.'] } : null;
  newSession('probe', [p], { probe: true, label: kindLabel, scores: [], intro });
}

/* ---------------- unit lifecycle: Baseline → Triage → Read → Release (PLAN §8) ---------------- */
function unitInfo(u) {
  const cs = D.cards.filter(c => c.unit === u.id);
  const base = (D.probes || []).filter(p => p.unit === u.id && p.kind === 'baseline');
  const baseDone = base.filter(p => probeDone(p.id)).length;
  const triaged = cs.filter(c => ST[c.id]?.seen).length;
  const known = cs.filter(c => ST[c.id]?.known).length;
  const open = unitOpen(u.id);
  const step = open ? 4 : baseDone < base.length ? 1 : triaged < cs.length ? 2 : 3;
  return { u, cs, base, baseDone, triaged, known, open, step,
    started: cs.filter(c => !isNew(c.id)).length, mature: cs.filter(c => { const s = ST[c.id]; return s && s.state === 'review' && s.s >= 21; }).length };
}
const nextUnit = () => D.units.find(u => u.track !== 'facts' && !unitOpen(u.id)) || null;
function factsQueue(unit) {
  const q = buildQueue(false, { unit });
  q.unshift(...dueLearning().filter(c => isFacts(c) && (!unit || c.unit === unit) && !q.includes(c)));
  return q;
}
function startFacts(unit) {
  const q = factsQueue(unit);
  if (!q.length) { toast('Nothing left here today.'); return; }
  const firstEver = !allEvents().some(e => e.k === 'rev');
  newSession('review', q, { label: 'Facts', facts: true, intro: firstEver ? REVIEW_INTRO : null });
}
function startStack(uid) {
  factQ = '';
  if (!unitOpen(uid)) M.units[uid] = { read: true, at: now(), u: now() };
  M.settings.stack = uid; M.settings.u = now(); markDirty('meta'); refreshGate();
  if (!factsQueue(uid).length && stackLeft(unitById[uid])) bonus = { day: today(), n: newIntroducedToday(true) + 5 };      // Start always starts
  if (factsQueue(uid).length) startFacts(uid); else { location.hash = '#facts'; render(); }
}
const olderFacts = () => { const cur = currentStack(); return factsQueue().filter(c => !isNew(c.id) && (c.unit !== cur?.id || !stackLeft(cur))); };
const triMins = n => Math.max(1, Math.round(n * 30 / 60));
function startBaseline(uid) {
  const ps = (D.probes || []).filter(p => p.unit === uid && p.kind === 'baseline' && !probeDone(p.id));
  if (!ps.length) return;
  newSession('probe', ps, { probe: true, label: 'Baseline', unit: uid, scores: [], intro: { title: 'Skip test', lines: [
    `First, ${plural(ps.length, 'question')} to see where you are. Not knowing is fine.`] } });
}
function startTriage(uid) {
  const cs = shuffle(D.cards.filter(c => c.unit === uid && !ST[c.id]?.seen));
  if (!cs.length) return;
  const total = D.cards.filter(c => c.unit === uid).length;
  newSession('triage', cs, { unit: uid, intro: { title: 'Skip test', lines: [
    `${plural(cs.length, 'card')}, about ${triMins(cs.length)} min. Answer first, then look. What you already know is skipped for a month.`, 'Stop whenever you like.'] } });
}
function runUnitStep(uid) {
  const inf = unitInfo(unitById[uid]);
  if (inf.step === 1) startBaseline(uid);
  else if (inf.step === 2) startTriage(uid);
  else { session = null; location.hash = '#units'; render(); }
}
function releaseUnit(uid) {
  M.units[uid] = { read: true, at: now(), u: now() }; markDirty('meta');
  refreshGate(); toast('Started. New cards arrive a few a day.');
  location.hash = '#today'; render();
}

/* ---------------- views ---------------- */
function render() {
  const v = (location.hash || '#today').slice(1);
  if (v !== 'review') M.lastView = '#' + v;
  $$('#tabs a').forEach(a => a.classList.toggle('on', a.dataset.v === v || (v === 'review' && ('#' + a.dataset.v) === (M.lastView || '#today'))));
  const el = $('#view');
  document.body.classList.toggle('focus', v === 'review' && !!session);
  if (!D) return;
  const views = { today: vToday, review: vSession, units: vUnits, facts: vFacts, browse: vBrowse, stats: vStats, settings: vSettings };
  el.innerHTML = (views[v] || vToday)();
  const art = $('article.card[data-anim]', el); if (art && session) session.animated = art.dataset.anim;
  bind(v); typeset(el);
}
window.addEventListener('hashchange', () => { if (location.hash !== '#review' && session) session = null; render(); });

function pillarCounts() {
  const out = {}; for (const p of PILLARS) out[p] = { total: 0, learned: 0, mature: 0 };
  for (const c of D.cards) {
    if (!unitOpen(c.unit) || !active(c.id) || isFacts(c)) continue;
    const o = out[c.pillar]; if (!o) continue; o.total++;
    const s = ST[c.id]; if (s && s.state !== 'new') o.learned++; if (s && s.state === 'review' && s.s >= 21) o.mature++;
  }
  return out;
}
/* Every page: one title, at most one filled button, then rows. Details open in a sheet. */
const plural = (n, w) => `${n} ${w}${n === 1 ? '' : 's'}`;
const row = (open, title, right = '', sub = '') => `<button class="rw" data-open="${esc(open)}"><span>${title}${sub ? `<small>${sub}</small>` : ''}</span><em>${right}</em></button>`;
const sheet = (title, html, onMount) => modal(`<div class="sheethead"><b>${title}</b><button class="ico" data-close aria-label="Close">✕</button></div>${html}`, onMount);
const subjectSize = u => factsUnits().filter(x => x.subject === u.subject).length;
const SHORT = { PR1: 'Gamma, chi-squared, t and F', PR2: 'Discrete distributions', PR3: 'Continuous distributions', PR6: 'Multivariate Normal', GE0: 'Geometry formulas', GE1: 'Curves, surfaces and curvature', VC1: 'Green, Stokes and divergence theorems', CA1: 'Limits, series and key integrals', TR1: 'Trigonometry', BM1: 'Algebra, logs, sums and complex numbers', CA5: 'Derivative and integral tables', IT1: 'Entropy and mutual information',
  LV1: 'Mixtures, EM, PCA and ICA', VI1: 'Variational inference', ML1: 'Machine learning basics', CL1: 'Classification', GN1: 'Generative models', KG1: 'Kernels and RKHS', LT1: 'PAC learning and VC dimension',
  RL1: 'Reinforcement learning basics', MF1: 'Infinitely wide networks', MP1: 'Classical mechanics', MP2: 'Partial differential equations', SD1: 'Signal detection and filters', BC1: 'Bayesian cognition', BC2: 'Probabilistic programs' };
const shortTitle = u => SHORT[u.id] ? SHORT[u.id] : u.track === 'facts' && subjectSize(u) === 1 ? u.subject : u.title.replace(/\s*\([^()]*\)\s*$/, '').replace(/:\s.*$/, '');
function unitRow(u, right) {
  const cs = D.cards.filter(c => c.unit === u.id && active(c.id));
  return row('unit:' + u.id, esc(shortTitle(u)), right ?? (unitOpen(u.id) ? `${cs.filter(c => !isNew(c.id)).length} of ${cs.length}` : ''));
}
function openRow(key) {
  const [kind, id] = [key.split(':')[0], key.slice(key.indexOf(':') + 1)];
  if (kind === 'unit') return unitSheet(unitById[id]);
  if (kind === 'fact') return factSheet(noteById[id]);
  if (kind === 'go') { location.hash = id; return; }
  if (kind === 'probe') { const p = dailyProbe(); if (p) startProbe(p, 'One question'); return; }
  if (kind === 'retry') return newSession('review', dueLearning(60 * 60000).sort((a, b) => ST[a.id].due - ST[b.id].due));
  if (kind === 'floor') return startReview(true);
  if (kind === 'older') return newSession('review', olderFacts(), { label: 'Facts', facts: true });
  if (kind === 'talk') return copySessionPack();
  if (kind === 'test') return startTest();
  if (kind === 'more') return sheet('More', moreRows().join(''), m => bindRows(m));
  if (kind === 'away') return sheet('Set aside', `<p class="mute">These come back by themselves after three weeks.</p>` + awayNotes().map(n => `<button class="rw" data-back="${esc(n.id)}"><span>${md(n.title)}</span><em>Bring back</em></button>`).join(''), m => $$('[data-back]', m).forEach(b => b.addEventListener('click', () => { logEvent({ k: 'unpark', c: b.dataset.back, t: now() }); rebuild(); m.remove(); render(); })));
}
function bindRows(el) {
  $$('[data-open]', el).forEach(b => b.addEventListener('click', () => { const m = b.closest('.modal'); if (m) m.remove(); openRow(b.dataset.open); }));
}
const awayNotes = () => Object.keys(PARK).filter(parked).map(id => noteById[id]).filter(Boolean);
function unitSheet(u) {
  const facts = u.track === 'facts', open = unitOpen(u.id), cs = D.cards.filter(c => c.unit === u.id && active(c.id) && (!facts || wanted(c)));
  const started = cs.filter(c => !isNew(c.id)).length, solid = cs.filter(c => ST[c.id]?.state === 'review' && ST[c.id].s >= 21).length;
  const waits = GATE[u.id]?.wait || [], easier = (u.first || []).filter(f => GATE[f]?.prog < 0.6 && unitById[f]);
  const inf = facts ? null : unitInfo(u);
  const act = facts ? (open && !stackLeft(u) ? '<p class="mute">You have learned this whole stack. It comes back for review by itself.</p>' : `<button class="btn primary block" data-a="stack">${open ? 'Continue' : 'Start'}</button>`)
    : open ? (waits.length ? `<p class="mute">New cards wait until you are further in: ${waits.map(w => esc(shortTitle(unitById[w]))).join(', ')}.</p><button class="btn block" data-a="force">Start them anyway</button>` : '')
    : `<button class="btn primary block" data-a="start">Start this unit</button>${inf.step < 3 ? '<div class="links mid"><button class="lnk" data-a="skip">I know some of this: skip test</button></div>' : ''}`;
  sheet(esc(shortTitle(u)), `<p>${md(u.welcome || u.summary)}</p>${zhOn() && u.welcome_zh ? `<p class="mute" lang="zh-Hant">${md(u.welcome_zh)}</p>` : ''}
    <p class="small mute">${open ? `${started} of ${cs.length} started · ${solid} solid` : plural(cs.length, 'card')}${u.difficulty ? ' · ' + ['', 'Beginner', 'Needs some basics', 'Advanced'][u.difficulty] : ''}${!open && easier.length ? `<br>Easier after: ${easier.map(f => esc(shortTitle(unitById[f]))).join(', ')}` : ''}</p>
    ${act}${facts ? '<button class="btn block gap" data-a="list">See all the formulas</button>' : ''}${(u.read || []).length ? `<details class="more"><summary>Optional reading</summary>${readList(u)}</details>` : ''}`, m => {
    const go = { start: () => releaseUnit(u.id), stack: () => startStack(u.id), list: () => formulaSheet(u), skip: () => runUnitStep(u.id), force: () => { M.units[u.id] = { ...M.units[u.id], force: 1, u: now() }; markDirty('meta'); refreshGate(); render(); } };
    $$('[data-a]', m).forEach(b => b.addEventListener('click', () => { m.remove(); go[b.dataset.a](); }));
  });
}
/* The cheat sheet of a stack: every formula in one list, for looking up. */
const roteNotes = u => { const ok = new Set(D.cards.filter(c => c.unit === u.id && !c.x).map(c => c.note)); return D.notes.filter(n => n.unit === u.id && ok.has(n.id)); };
const formulaItem = n => `<div class="fi"><h4>${md(n.title)}</h4><div class="stmt">${md(n.statement)}</div></div>`;
function formulaSheet(u) {
  sheet(esc(shortTitle(u)), roteNotes(u).map(formulaItem).join(''));
}
function factSheet(n) {
  const u = unitById[n.unit], cur = currentStack() === u;
  sheet(md(n.title), `<div class="stmt">${md(n.statement)}</div>${n.conventions ? `<div class="stmt mute">${md(n.conventions)}</div>` : ''}<p class="small mute">In the stack: ${esc(shortTitle(u))}</p>
    ${stackLeft(u) ? `<button class="btn primary block" data-a="s">${cur ? 'Continue' : 'Learn'} this stack</button>` : ''}`, m => { const b = $('[data-a]', m); if (b) b.addEventListener('click', () => { m.remove(); startStack(u.id); }); });
}
/* Find a fact by name: "green thm", "poisson pmf", "law of cosines". */
let factQ = '';
const plainText = t => String(t || '').toLowerCase().replace(/[\u2018\u2019']/g, '').replace(/[\u2013\u2014-]/g, ' ').replace(/\bthm\b/g, 'theorem').replace(/\bdist\b/g, 'distribution').replace(/\bvar\b/g, 'variance').replace(/\bgaussian\b/g, 'normal').replace(/\bchi (square|squared)\b/g, 'chi square').replace(/\u03c7\u00b2/g, 'chi square');
let factIndex = null;
const hasWord = (t, w) => (' ' + t.replace(/[^\p{L}\p{N}\u00b2]+/gu, ' ')).includes(' ' + w);
const queryWords = q => plainText(q).split(/[^\p{L}\p{N}\u00b2]+/u).filter(w => w && !/^(of|the|a|an|for|and|in)$/.test(w));
function findStacks(q) {
  const ws = queryWords(q);
  return ws.length ? factsUnits().filter(u => { const t = plainText(shortTitle(u) + ' ' + u.subject); return ws.every(w => hasWord(t, w)); }).slice(0, 4) : [];
}
function findFacts(q) {
  const ws = queryWords(q); if (!ws.length) return [];
  factIndex = factIndex || factsUnits().flatMap(u => roteNotes(u).map(n => ({ n, u, t: plainText(n.title), all: plainText([n.title, shortTitle(u), u.subject, u.title, n.statement, ...D.cards.filter(c => c.note === n.id && !c.x).map(c => c.front)].join(' ')) })));
  const has = hasWord;
  return factIndex.map(x => ({ ...x, k: ws.every(w => has(x.all, w)) ? ws.filter(w => has(x.t, w)).length + 0.1 : 0 })).filter(x => x.k).sort((a, b) => b.k - a.k).slice(0, 30);
}
function moreRows() {
  const out = [];
  if (dueReviews().length) out.push(row('floor', 'Short day', '10 cards', 'Reviews only, about 5 minutes'));
  if (allEvents().some(e => e.k === 'rev')) {
    out.push(row('talk', 'Talk it through with Claude', '', 'Copies a briefing to paste into a chat, about 20 minutes'));
    out.push(row('test', 'Monthly test', '', '10 cards from memory, does not change your schedule'));
  }
  return out;
}
function vToday() {
  const md_ = mode();
  const q = buildQueue(); const learn = dueLearning().filter(c => !q.includes(c)).length; const nq = q.filter(c => isNew(c.id)).length;
  const soon = dueLearning(60 * 60000).filter(c => ST[c.id].due > now());
  const total = q.length + learn, mins = estMinutes(q) + Math.round(learn * 0.5);
  const evs = reviewsOnDay(today()), minsToday = Math.max(1, Math.round(evs.reduce((a, e) => a + (e.du || 0), 0) / 60000));
  const nu = nextUnit();
  if (!D.units.some(u => unitOpen(u.id))) return `<h2>Welcome</h2>
    <p class="lead">Learn formulas and theorems by heart, about 15 minutes a day. Each one is explained first, then quizzed until it sticks.</p>
    <button class="btn primary block" data-open="go:#facts">Pick a stack</button>
    ${nu ? `<div class="rows">${row('go:#units', 'Or rebuild your math from zero')}</div>` : ''}`;
  const wait = soon.length ? Math.max(1, Math.ceil((Math.min(...soon.map(c => ST[c.id].due)) - now()) / 60000)) : 0;
  const [title, line] = total ? ['Today', [q.length - nq ? plural(q.length - nq, 'review') : '', nq ? `${nq} new` : '', learn ? `${learn} to retry` : '', `about ${Math.max(1, mins)} min`].filter(Boolean).join(' · ')]
    : soon.length ? ['Short break', `${plural(soon.length, 'card')} to retry in about ${wait} min.`]
    : evs.length ? ['Done for today', `${plural(evs.length, 'card')} in ${minsToday} min. See you tomorrow.`] : ['All caught up', 'Nothing is due right now.'];
  const note = md_ === 'ret' ? 'Welcome back. The backlog is spread over a week.' : pausedReason();
  const showNext = nu && D.units.some(u => u.track !== 'facts' && unitOpen(u.id)) && (!newPool().length || nu.roadmap < 0 && !D.units.some(u => u.roadmap < 0 && unitOpen(u.id)));
  const rows = [soon.length && !total ? row('retry', 'Retry now') : '', showNext ? row('unit:' + nu.id, 'Next unit', '', esc(shortTitle(nu))) : '',
    dailyProbe() ? row('probe', 'One question to think about', '3 min') : '', moreRows().length ? row('more', 'More') : ''].join('');
  return `<h2>${title}</h2><p class="lead mute">${line}</p>${note ? `<p class="mute">${esc(note)}</p>` : ''}
  ${total ? '<button class="btn primary block" id="go">Start</button>' : ''}${rows ? `<div class="rows">${rows}</div>` : ''}`;
}
function srcLine(n) {
  return (n?.source || []).map(s => { const so = D.sources[s.src] || {}; const t = esc(so.title || s.src) + (s.loc ? ', ' + esc(s.loc) : '');
    return so.url && /^https:\/\//.test(so.url) ? `<a href="${esc(so.url)}" target="_blank" rel="noopener">${t}</a>` : t; }).join('; ');
}
function vSession() {
  if (!session) return `<h2>No session</h2><p><a href="#today">Back to Today</a></p>`;
  if (session.phase === 'intro') return vIntro();
  if (session.kind === 'probe') return vProbe();
  const c = current();
  if (!c && session.kind === 'triage') {
    const inf = unitInfo(unitById[session.unit]);
    const known = session.res.filter(Boolean).length;
    return `<h2>Skip test done</h2><p class="lead mute">You know ${known} of ${session.done}. The rest will be taught.</p>
      <button class="btn primary block" id="relu">Start this unit</button><div class="rows"><button class="rw" id="end"><span>Later</span></button></div>`;
  }
  if (!c) {
    const soon = session.kind === 'review' ? dueLearning(60 * 60000).filter(x => !session.facts || isFacts(x)) : [];
    const mins = soon.length ? Math.max(1, Math.ceil((Math.min(...soon.map(x => ST[x.id].due)) - now()) / 60000)) : 0;
    const spent = Math.max(1, Math.round((session.undo.reduce((a, u) => a + (u.ev.du || 0), 0)) / 60000));
    const title = { test: 'Test part 1 finished', floor: 'Floor done', review: soon.length ? 'Short break' : session.facts ? 'Facts done' : 'Done for today' }[session.kind];
    const msg = session.kind === 'test' ? `Score: ${session.res.filter(Boolean).length}/${session.res.length} recalled cold.`
      : soon.length ? `${session.done} card${session.done === 1 ? '' : 's'} in ${spent} min. The ${soon.length} you missed come${soon.length === 1 ? 's' : ''} back in about ${mins} min: a short gap makes the retry count. Come back then (they’ll wait on Today), or retry now.`
      : `${session.done} card${session.done === 1 ? '' : 's'} in ${spent} min.${session.kind === 'floor' ? ' A floor day counts as a full day.' : ' See you tomorrow.'}`;
    return `<h2>${title}</h2><p class="lead">${msg}</p>
    <div class="row">${soon.length ? '<button class="btn primary" id="now">Retry them now</button>' : ''}<button class="btn ${soon.length ? '' : 'primary'}" id="end">${session.kind === 'test' && session.next?.length ? 'Continue to transfer probes' : soon.length ? 'Later' : session.facts ? 'Done' : 'Back to Today'}</button>${session.undo.length ? '<button class="btn ghost" id="undo">Undo last</button>' : ''}</div>`;
  }
  if (session.phase === 'front' && !session.lat && (session.kind === 'review' || session.kind === 'floor') && needsLesson(c)) session.phase = 'lesson';
  const n = noteById[c.note], u = unitById[c.unit], s = ST[c.id];
  const left = session.queue.length - session.i;
  const front = M.rephrase[c.id]?.text || c.front;
  const head = `<div class="shead"><button class="ico" id="end" aria-label="End session">✕</button><div class="progress"><i style="width:${100 * session.i / Math.max(1, session.queue.length)}%"></i></div><span class="cnt" aria-label="${left} left">${left}</span>${session.undo.length ? '<button class="ico" id="undo" aria-label="Undo last card">↶</button>' : ''}</div>`;
  if (session.phase === 'lesson') return `${head}${vLesson(c, n, u)}`;
  if (session.phase === 'front') {
    return `${head}<article class="card p-${c.pillar} ${session.animated === c.id + session.i ? '' : 'fresh'}" data-anim="${esc(c.id + session.i)}">
      <div class="q">${md(front)}</div>
      <textarea id="answer" rows="2" placeholder="Type your answer, or say it aloud">${esc(session.answer)}</textarea>
      <div class="links">${dictation ? '<button class="lnk" id="mic">Speak</button>' : ''}<button class="lnk" id="help">Help</button></div>
    </article>
    <div class="gradebar two"><button class="g" id="dk">Don’t know</button><button class="g solid" id="reveal">Show answer</button></div>`;
  }
  return `${head}<article class="card p-${c.pillar}" data-anim="${esc(c.id + session.i)}">
    <div class="q">${md(front)}</div>
    <div class="ans">
      ${session.answer.trim() ? `<div class="you"><span>You said</span>${esc(session.answer)}</div>` : ''}
      ${c.back.map((b, i) => multi(c) ? `<div class="chk ${session.got.has(i) ? 'got' : ''}" data-i="${i}" role="checkbox" aria-checked="${session.got.has(i)}" tabindex="0"><span class="box"></span><span class="it">${md(b.t)}</span></div>` : `<div class="al it">${md(b.t)}</div>`).join('')}
    </div>
    <div class="links"><button class="lnk" id="help">Explain</button></div></article>
  ${gradeBar(c)}`;
}
// Several answer lines, and the learner did attempt it: each line can be ticked by itself.
const multi = c => c.back.length > 1 && !session.dk;
// Explanations and card tools live in one sheet, so the card itself stays quiet.
function helpSheet(c) {
  const n = noteById[c.note], back = session.phase === 'back', inReview = session.kind === 'review' || session.kind === 'floor';
  const related = (n?.related || []).map(id => noteById[id]?.title).filter(Boolean);
  const words = wordList(n);
  const flagged = M.flags[c.id] && !M.flags[c.id].done;
  modal(`<div class="sheethead"><b>${back ? md(n?.title || '') : 'Help'}</b><button class="ico" data-close aria-label="Close">✕</button></div>
    ${back ? (n?.plain ? lessonBody(n) : '') : n?.plain && inReview ? '<button class="btn block" data-h="teach">Teach me this again</button>' : ''}
    ${words ? `<h4>Words and symbols</h4>${words}` : ''}
    ${back ? `<details class="term"><summary>More</summary>${c.extra ? `<div class="stmt">${md(c.extra)}</div>` : ''}<div class="stmt">${md(n?.statement)}</div>${n?.intuition ? `<div class="stmt">${md(n.intuition)}</div>` : ''}${n?.conventions ? `<p>Conventions: ${md(n.conventions)}</p>` : ''}${related.length ? `<p>Connected to: ${related.map(esc).join(' · ')}</p>` : ''}<p class="small mute">${c.vb === 'unverifiable' ? 'Not verified. ' : ''}Source: ${srcLine(n) || '—'}</p></details>
    ${sample ? '<button class="btn block" data-h="ask">Ask Claude to explain</button><div class="ai hidden" id="ai"></div>' : ''}` : ''}
    <div class="links">${inReview ? '<button class="lnk" data-h="park">Too hard for now</button>' : ''}<button class="lnk" data-h="flag">${flagged ? 'Flagged' : 'Report a problem'}</button><button class="lnk" data-h="reph">Reword the question</button></div>`, m => {
    const go = { teach: () => { session.phase = 'lesson'; window.scrollTo(0, 0); render(); }, park: () => park(c), flag: () => flagDialog(c.id), reph: () => rephraseDialog(c.id) };
    $$('[data-h]', m).forEach(b => b.addEventListener('click', () => { if (b.dataset.h === 'ask') { b.disabled = true; askClaude(c, $('#ai', m)); } else { m.remove(); go[b.dataset.h](); } }));
  });
}
const zhOn = () => +M.settings.zh !== 0;
function lessonBody(n) {
  return `<div class="stmt">${md(n.plain)}</div>${zhOn() && n.zh ? `<div class="zh" lang="zh-Hant">${md(n.zh)}</div>` : ''}${n.example ? `<div class="eg"><b class="small">Example</b><div class="stmt">${md(n.example)}</div></div>` : ''}`;
}
function wordList(n) {
  return (n?.terms || []).map(t => D.glossary?.[t]).filter(Boolean).map(t => `<details class="term"><summary><span>${t.sym ? md(t.sym) + ' · ' : ''}<b>${md(t.name)}</b> <span class="mute" lang="zh-Hant">${esc(t.zh)}</span></span></summary><p>${md(t.plain)}</p>${t.ex ? `<p class="mute">${md(t.ex)}</p>` : ''}</details>`).join('');
}
function vLesson(c, n, u) {
  const words = wordList(n);
  return `<article class="card p-${c.pillar} lesson"><div class="meta"><span class="tag">New idea</span><button class="lnk" id="zh" style="margin-left:auto">${zhOn() ? 'Hide 中文' : 'Show 中文'}</button></div>
    <h3 class="lt">${md(n.title)}</h3>${lessonBody(n)}
    ${words ? `<details class="words"><summary>Words and symbols</summary>${words}</details>` : ''}</article>
    <div class="gradebar"><button class="g solid" id="lgot">Got it</button>
    <div class="links"><button class="lnk" id="lknow">I knew this already</button><button class="lnk" id="park">Too hard for now</button></div></div>`;
}
function met(c, later) {
  logEvent({ k: 'meet', c: c.note, t: now() }); MET.add(c.note);
  if (later) { session.queue.splice(session.i, 1); session.queue.splice(Math.min(session.i + 2, session.queue.length), 0, c); }
  Object.assign(session, { phase: 'front', t0: now(), lat: 0, answer: '', misses: new Set(), got: new Set(), dk: false });
  window.scrollTo(0, 0); render();
}
function park(c) {
  logEvent({ k: 'park', c: c.note, t: now() }); rebuild();
  session.queue = session.queue.filter((x, i) => i < session.i || x.note !== c.note);
  Object.assign(session, { phase: 'front', t0: now(), lat: 0, answer: '', misses: new Set(), got: new Set(), grade: null, ai: null, dk: false });
  toast('Set aside for three weeks. Bring it back any time from Learn.'); window.scrollTo(0, 0); render();
}
function gradeBar(c) {
  const pv = session.kind === 'review' || session.kind === 'floor' ? F.preview(ST[c.id] || F.newCard(), now(), optFor(c)) : null;
  const all = new Set(c.back.map((b, i) => i)), when = miss => { if (!pv) return ''; const keep = session.misses; session.misses = miss; const g = computedGrade(c); session.misses = keep; return `<small>${g === 1 ? 'again in ' : 'next in '}${pv[g]}</small>`; };
  if (session.dk) return `<div class="gradebar"><button class="g solid" id="gnext">Continue${when(all)}</button></div>`;
  if (session.got.size) {
    const k = session.got.size, miss = new Set([...all].filter(i => !session.got.has(i)));
    return `<div class="gradebar"><button class="g solid" id="gnext"><span>${miss.size ? `I got ${k} of ${all.size}` : 'I got it all'}</span>${when(miss)}</button></div>`;
  }
  return `<div class="gradebar two"><button class="g" id="gmiss"><span>Missed it</span>${when(all)}</button><button class="g" id="ggot"><span>${multi(c) ? 'Got it all' : 'Got it'}</span>${when(new Set())}</button></div>
    ${multi(c) ? '<p class="hint">Got only part? Tap the lines you got.</p>' : ''}`;
}
function vIntro() {
  const it = session.intro;
  return `<div class="row small mute"><span style="margin-left:auto"></span><button class="btn ghost slim" id="end">Cancel</button></div>
    <div class="hello"><h3>${it.title}</h3>${it.lines.map(l => `<p>${l}</p>`).join('')}
    <button class="btn primary block" id="begin" style="margin-top:12px">${it.btn || 'Begin'}</button></div>`;
}
function vProbe() {
  const p = session.queue[session.i];
  if (!p) {
    if (session.label === 'Baseline' && session.unit) {
      const inf = unitInfo(unitById[session.unit]);
      return `<h2>First part done</h2><p class="lead mute">Next, the cards.</p>
        <button class="btn primary block" id="flow">Continue</button>
        <div class="row" style="margin-top:12px"><button class="btn ghost" id="end">Later</button></div>`;
    }
    return `<h2>${session.queue.length > 1 ? 'Probes done' : 'Probe done'}</h2><p class="lead mute">Saved.</p><div class="row"><button class="btn primary" id="end">Done</button></div>`;
  }
  const n = session.queue.length;
  const head = `<div class="shead"><button class="ico" id="end" aria-label="End">✕</button><div class="progress"><i style="width:${100 * session.i / n}%"></i></div><span class="cnt">${n - session.i}</span></div>`;
  if (session.phase === 'front') return `${head}<article class="card p-${p.pillar} fresh" data-anim="${esc(p.id)}"><div class="meta"><span class="tag">${PILLAR_NAME[p.pillar]} · unseen question</span></div><div class="q">${md(p.q)}</div>
    <textarea id="answer" rows="5" placeholder="A few lines are enough…">${esc(session.answer)}</textarea>
    <div class="row" style="margin-top:10px">${dictation ? '<button class="btn" id="mic">Speak</button>' : ''}<button class="btn primary" id="reveal" ${session.answer.trim() ? '' : 'disabled'}>Show answer</button></div>
    <p class="small mute" style="margin:8px 0 0">No idea? <button class="lnk" id="dk" style="padding:0 2px">Don’t know</button></p></article>`;
  const scored = session.scores.filter(x => x !== undefined).length;
  return `${head}<article class="card p-${p.pillar}" data-anim="${esc(p.id)}"><div class="meta"><span class="tag">${PILLAR_NAME[p.pillar]} · unseen question</span></div><div class="q">${md(p.q)}</div>
    ${session.answer.trim() ? `<div class="mine"><span class="small mute">Your answer</span><div>${esc(session.answer)}</div></div>` : `<div class="mine small mute">You didn’t know. That’s the point of a baseline: score it all Missed.</div>`}
    <div class="ans"><div class="small mute">Model answer</div><div class="stmt">${md(p.answer)}</div>
    <div class="small mute" style="margin:12px 0 4px"><b>Score each line</b> against your answer.</div>
    ${p.rubric.map((r, i) => `<div class="rub"><span>${md(r)}</span><span class="seg">${[[0, 'Missed'], [1, 'Partly'], [2, 'Got it']].map(([v, l]) => `<button class="${session.scores[i] === v ? 'on' : ''}" data-r="${i}" data-v="${v}">${l}</button>`).join('')}</span></div>`).join('')}
    ${p.rubric.length > 1 ? `<div class="row" style="margin-top:8px"><button class="lnk" data-rall="0">All missed</button><button class="lnk" data-rall="2">All got it</button></div>` : ''}
    </div></article>
    <div class="gradebar one"><button class="btn primary" id="psave" style="min-height:52px" ${scored === p.rubric.length ? '' : 'disabled'}>${scored === p.rubric.length ? (session.i + 1 < n ? 'Save · next question' : 'Save') : `Score ${p.rubric.length - scored} more line${p.rubric.length - scored === 1 ? '' : 's'}`}</button></div>`;
}
function readList(u) {
  return `<ul class="read">${(u.read || []).map(r => { const so = D.sources[r.src] || {}; const t = esc(so.title || r.src);
    return `<li>${so.url && /^https:\/\//.test(so.url) ? `<a href="${esc(so.url)}" target="_blank" rel="noopener">${t}</a>` : t}${r.loc ? ', ' + esc(r.loc) : ''}${r.note ? ` <span class="mute">(${esc(r.note)})</span>` : ''}</li>`; }).join('')}</ul>`;
}
function vUnits() {
  const us = D.units.filter(u => u.track !== 'facts'), on = us.filter(u => unitOpen(u.id)), off = us.filter(u => !unitOpen(u.id)), away = awayNotes();
  return `<h2>Learn</h2>
  ${on.length ? `<div class="rows">${on.map(u => unitRow(u)).join('')}</div>` : ''}
  ${off.length ? `<h3>${on.length ? 'Coming up' : 'In this order'}</h3><div class="rows">${off.map((u, i) => unitRow(u, i ? '' : on.length ? 'Next' : 'Start here')).join('')}</div>` : ''}
  ${away.length ? `<h3>Set aside</h3><div class="rows">${row('away', 'Too hard for now', String(away.length))}</div>` : ''}`;
}
const AREAS = [
  ['Algebra, trigonometry and geometry', ['Basic college math', 'Geometry', 'Quick estimates']],
  ['Calculus and equations', ['Calculus and analysis', 'Mathematical methods', 'Complex analysis']],
  ['Linear algebra', ['Linear algebra']],
  ['Probability', ['Probability', 'Stochastic processes and calculus', 'Monte Carlo methods', 'High-dimensional probability and RMT', 'Random matrix theory', 'Measure theory']],
  ['Statistics and inference', ['Statistics', 'Probabilistic inference', 'Information theory', 'Causality', 'Bayesian nonparametrics']],
  ['Machine learning', ['Machine learning', 'Deep learning', 'Kernels and Gaussian processes', 'Optimisation', 'Learning theory', 'Reinforcement learning', 'Mean-field theory of networks', 'Control theory', 'Connections']],
  ['Physics', ['Thermodynamics and statistical physics', 'Mathematical physics', 'Dynamical systems']],
  ['Brain and mind', ['Neuroscience', 'Bayesian cognition']],
  ['Pure mathematics', ['Functional analysis', 'Groups and representations', 'Topology', 'Logic']],
  ['Computer science', ['Theory of computation', 'Programming']]];
const stackOrder = () => { const fu = factsUnits(), listed = new Set(AREAS.flatMap(a => a[1]));
  return [...AREAS, ['Other', [...new Set(fu.map(u => u.subject).filter(x => !listed.has(x)))]]].map(([name, subs]) => [name, subs.flatMap(x => fu.filter(u => u.subject === x))]).filter(a => a[1].length); };
function nextStack(u) {           // the next unfinished stack in the same area, else the first unfinished one
  const areas = stackOrder().map(a => a[1]), same = areas.find(a => a.includes(u)) || [];
  return [...same.slice(same.indexOf(u) + 1), ...same, ...areas.flat()].find(x => x !== u && stackLeft(x)) || null;
}
const stackCount = u => { const cs = D.cards.filter(c => c.unit === u.id && active(c.id) && wanted(c)); return [cs.filter(c => !isNew(c.id)).length, cs.length]; };
const stackRow = u => { const [k, n] = stackCount(u); return row('unit:' + u.id, esc(shortTitle(u)), !unitOpen(u.id) || !k ? '' : !stackLeft(u) ? 'Learned' : `${k} of ${n}`); };
function vFacts() {
  const cur = currentStack(), older = cur ? olderFacts().length : 0;
  let top;
  if (!cur) top = '<p class="lead mute">Formulas and theorems to know by heart, one stack at a time. Pick a stack to start.</p>';
  else {
    const [k, n] = stackCount(cur), done = !stackLeft(cur), ready = done ? 0 : factsQueue(cur.id).length, next = done ? nextStack(cur) : null;
    top = `<div class="now"><h4>${esc(shortTitle(cur))}</h4><div class="bar"><i class="b-recall" style="width:${100 * k / Math.max(1, n)}%"></i></div><p class="mute">${done ? 'You have learned this whole stack.' : `${k} of ${n} learned`}${!ready && !done ? ' · done for today' : ''}</p></div>
    ${ready ? `<button class="btn primary block" id="fgo">${k ? 'Continue' : 'Start'}</button>`
      : next ? `<button class="btn primary block" data-stack="${esc(next.id)}">Next stack: ${esc(shortTitle(next))}</button>`
      : done ? '' : '<button class="btn block" id="fmore">Learn 5 more</button>'}`;
  }
  return `<h2>Facts</h2>${top}
  ${older ? `<div class="rows">${row('older', 'Review what you learned', String(older))}</div>` : ''}
  <h3>${cur ? 'All stacks' : 'Stacks'}</h3>
  <input type="search" id="fq" class="find" placeholder="Find a formula, like Green’s theorem" aria-label="Find a formula" value="${esc(factQ)}">
  <div id="flist">${factList()}</div>`;
}
function factList() {
  if (factQ.trim()) { const us = findStacks(factQ), r = findFacts(factQ); return `<div class="rows">${us.map(u => row('unit:' + u.id, esc(shortTitle(u)), 'Stack')).join('')}${r.map(x => row('fact:' + x.n.id, md(x.n.title), '', esc(shortTitle(x.u)))).join('')}</div>${r.length + us.length ? '' : '<p class="mute">Nothing found. Try one word of the name.</p>'}`; }
  return `<div class="rows">${stackOrder().map(([name, us]) => `<details class="grp"${OPEN.has(name) ? ' open' : ''} data-grp="${esc(name)}"><summary><span>${esc(name)}</span></summary>${us.map(stackRow).join('')}</details>`).join('')}</div>`;
}
const bindAreas = () => $$('[data-grp]').forEach(d => d.addEventListener('toggle', () => { if (d.isConnected) d.open ? OPEN.add(d.dataset.grp) : OPEN.delete(d.dataset.grp); }));
const OPEN = new Set();        // which areas are unfolded
let browseQ = '', browseF = 'all';
function vBrowse() {
  const q = browseQ.toLowerCase();
  const list = D.cards.filter(c => {
    const s = ST[c.id];
    if (browseF === 'mine' && isNew(c.id)) return false;
    if (browseF === 'flagged' && !(M.flags[c.id] && !M.flags[c.id].done)) return false;
    if (browseF === 'leech' && !s?.leech) return false;
    if (q && !(c.front + ' ' + c.back.map(b => b.t).join(' ') + ' ' + (noteById[c.note]?.title || '') + ' ' + (unitById[c.unit]?.subject || '')).toLowerCase().includes(q)) return false;
    return true;
  });
  return `<h2>Cards</h2>
  <input type="search" id="q" placeholder="Search" aria-label="Search cards" value="${esc(browseQ)}">
  <div class="links">${[['all', 'All'], ['mine', 'Started'], ['leech', 'Struggling'], ['flagged', 'Reported']].map(([v, l]) => `<button class="lnk${browseF === v ? ' on' : ''}" data-f="${v}">${l}</button>`).join('')}</div>
  <div class="rows">${list.slice(0, 40).map(c => `<button class="rw" data-card="${esc(c.id)}"><span class="q2">${md(c.front.replace(/\s+/g, ' '))}</span></button>`).join('')}</div>
  <p class="small mute">${list.length > 40 ? `Showing 40 of ${list.length}. Search to narrow.` : list.length ? plural(list.length, 'card') : 'No cards match.'}</p>`;
}
function isSlow(c) {
  const s = ST[c.id]; if (!s || !s.lats || s.lats.length < 3 || s.s < 21) return false;
  return s.lats.every(l => l > (THRESH[c.type] ?? 15) * 1000);
}
function vStats() {
  const t = today();
  // P1 fluency: mature name-cued recall cards whose median latency (last 3) is under threshold
  const rc = D.cards.filter(c => ['define', 'state', 'cloze'].includes(c.type) && ST[c.id]?.state === 'review' && ST[c.id].s >= 21 && (ST[c.id].lats || []).length);
  const fluent = rc.filter(c => { const ls = ST[c.id].lats.slice().sort((a, b) => a - b); return ls[Math.floor(ls.length / 2)] <= (THRESH[c.type]) * 1000; }).length;
  const pe = probeEvents().filter(e => probeById[e.c].kind !== 'baseline');
  const score = p => { const xs = pe.filter(e => probeById[e.c].pillar === p).map(e => (e.sc || []).reduce((a, b) => a + b, 0) / Math.max(1, (e.sc || []).length)); return xs.length ? xs.reduce((a, b) => a + b, 0) / xs.length : null; };
  const conn = score('connect'), est = score('estimate');
  const last30 = []; for (let i = 0; i < 30; i++) last30.push(...reviewsOnDay(t - i));
  const ret = pred => { const rs = last30.filter(e => e.ls === 'review' && pred(byId[e.c] || {})); return rs.length ? Math.round(100 * rs.filter(e => e.g >= 2).length / rs.length) + '%' : '—'; };
  const min7 = Math.round(Array.from({ length: 7 }, (_, i) => reviewsOnDay(t - i).reduce((a, e) => a + (e.du || 0), 0)).reduce((a, b) => a + b, 0) / 7 / 60000);
  let adh = 0; for (let i = 0; i < 30; i++) if (reviewsOnDay(t - i).length) adh++;
  const flags = Object.values(M.flags).filter(f => f.at > now() - 30 * F.DAY).length;
  const gv = governor(); const eff = Math.min(gv.allowed, +M.settings.maxNew, MODES[M.mode.m].max, 99); const fc = gv.sim(eff); const fmax = Math.max(+M.settings.budgetMax, ...fc);
  const weekly = []; for (let w = 0; w < 13; w++) weekly.push(fc.slice(w * 7, w * 7 + 7).reduce((a, b) => a + b, 0) / 7);
  const counts = { new: 0, learning: 0, young: 0, mature: 0, susp: 0 };
  for (const c of D.cards) { const s = ST[c.id]; if (!s || s.state === 'new') counts.new++; else if (s.susp || s.retired) counts.susp++; else if (s.state !== 'review') counts.learning++; else if (s.s >= 21) counts.mature++; else counts.young++; }
  const heat = []; for (let i = 59; i >= 0; i--) heat.push(reviewsOnDay(t - i).length); const hmax = Math.max(1, ...heat);
  const pc = pillarCounts(), learned = D.cards.length - counts.new;
  let run = 0; for (let i = reviewsOnDay(t).length ? 0 : 1; reviewsOnDay(t - i).length; i++) run++;
  const line = (k, v) => `<div class="kv"><span>${k}</span><b>${v}</b></div>`;
  return `<h2>Progress</h2>
  <div class="trio"><div><b>${learned}</b><span>learned</span></div><div><b>${counts.mature}</b><span>solid</span></div><div><b>${run}</b><span>day${run === 1 ? '' : 's'} in a row</span></div></div>
  <h3>Last 60 days</h3>
  <div class="heat">${heat.map(n => `<i title="${n}" style="${n ? `background:var(--good);opacity:${0.25 + 0.75 * n / hmax}` : ''}"></i>`).join('')}</div>
  ${PILLARS.some(p => pc[p].total) ? `<h3>Main units</h3>${PILLARS.map(p => { const o = pc[p], w = o.total ? 100 * o.mature / o.total : 0, w2 = o.total ? 100 * (o.learned - o.mature) / o.total : 0;
    return `<div class="pill"><span>${PILLAR_NAME[p]}</span><div class="bar"><i class="b-${p}" style="width:${w}%"></i><i class="b-${p}" style="width:${w2}%;opacity:.35"></i></div><em>${o.learned} of ${o.total}</em></div>`; }).join('')}` : ''}
  <details class="grp solo"><summary><span>More numbers</span></summary>
    ${line('Minutes a day, last week', min7)}${line('Days studied, last 30', adh)}
    ${line(`Remembered, core (target ${Math.round(100 * M.settings.retCore)}%)`, ret(c => c.core !== false))}${line(`Remembered, other (target ${Math.round(100 * M.settings.retWide)}%)`, ret(c => c.core === false))}
    ${line('Quick recall (target 70%)', rc.length ? Math.round(100 * fluent / rc.length) + '%' : '—')}${line('Connecting questions (target 1.5)', conn === null ? '—' : conn.toFixed(2) + ' / 2')}${line('Estimating questions (target 80%)', est === null ? '—' : Math.round(50 * est) + '%')}
    ${line('Being learned', counts.learning + counts.young)}${line('Not started', counts.new)}${line('Paused or retired', counts.susp)}
    <h3>Minutes a day, next 13 weeks</h3>
    ${weekly.map((m, w) => `<div class="fc"><span class="mute">Week ${w + 1}</span><div class="bar"><i class="b-recall" style="width:${Math.min(100, 100 * m / fmax)}%"></i></div><span class="n">${m.toFixed(0)}</span></div>`).join('')}
  </details>`;
}
function vSettings() {
  const st = M.settings, open = Object.entries(M.flags).filter(([, v]) => !v.done);
  const f = (k, label, type = 'number', step = 1) => `<label class="field"><span>${label}</span><input type="${type}" data-k="${k}" value="${esc(st[k])}" step="${step}"></label>`;
  return `<h2>Settings</h2>
  <div class="rows">
    <label class="field"><span>Pace</span><select id="mode">${[['normal', 'Normal'], ['busy', 'Busy'], ['vacation', 'No new cards']].map(([k, l]) => `<option value="${k}" ${M.mode.m === k ? 'selected' : ''}>${l}</option>`).join('')}</select></label>
    ${f('maxNew', 'New cards a day')}${f('factsNew', 'New facts a day')}
    <label class="field"><span>Also ask worked questions in Facts</span><input type="checkbox" id="prset" ${+st.practice ? 'checked' : ''}></label>
    <label class="field"><span>Chinese explanations</span><input type="checkbox" id="zhset" ${zhOn() ? 'checked' : ''}></label>
  </div>
  <div class="rows">
    <details class="grp"><summary><span>Advanced</span></summary>
      ${f('budget', 'Minutes a day, average')}${f('budgetMax', 'Minutes a day, most')}${f('capAbs', 'Most reviews a day')}${f('rollover', 'New day starts at hour')}
      ${f('retCore', 'Target memory, core', 'number', 0.01)}${f('retWide', 'Target memory, other', 'number', 0.01)}${f('maxInterval', 'Longest gap (days)')}${f('learnSteps', 'First retry (minutes)', 'text')}${f('relearnSteps', 'Retry after a miss (minutes)', 'text')}</details>
    <details class="grp"><summary><span>Backup</span></summary><button class="rw" id="export"><span>Save a backup</span></button><button class="rw" id="import"><span>Restore a backup</span></button><button class="rw" id="anki"><span>Export to Anki</span></button></details>
    <details class="grp"><summary><span>Problem cards</span><em>${open.length || ''}</em></summary><button class="rw" id="copyflags"><span>Copy the list for Claude</span></button>${open.map(([id, v]) => `<button class="rw" data-card="${esc(id)}"><span>${esc(v.text || id)}</span></button>`).join('')}</details>
  </div>
  <div class="rows">${row('go:#browse', 'Browse all cards')}</div>
  <p class="small mute">${D.cards.length} cards · updated ${esc(String(D.built).slice(0, 10))}</p>`;
}

/* ---------------- events ---------------- */
function bind(v) {
  const on = (sel, ev, fn) => { const el = $(sel); if (el) el.addEventListener(ev, fn); };
  bindRows($('#view'));
  on('#go', 'click', () => startReview(false));
  on('#fgo', 'click', () => startFacts(currentStack().id));
  on('#fmore', 'click', () => { bonus = { day: today(), n: newIntroducedToday(true) + 5 }; startFacts(currentStack().id); });
  $$('[data-stack]').forEach(b => b.addEventListener('click', () => startStack(b.dataset.stack)));
  if (v === 'review' && session) {
    on('#begin', 'click', () => { session.phase = 'front'; session.t0 = now(); render(); });
    on('#dk', 'click', dontKnow);
    on('#help', 'click', () => helpSheet(current()));
    on('#lgot', 'click', () => met(current(), true));
    on('#lknow', 'click', () => met(current(), false));
    on('#park', 'click', () => park(current()));
    on('#zh', 'click', () => { M.settings.zh = zhOn() ? 0 : 1; M.settings.u = now(); markDirty('meta'); render(); });
    on('#relu', 'click', () => { const u = session.unit; session = null; releaseUnit(u); });
    on('#flow', 'click', () => { const u = session.unit; session = null; runUnitStep(u); });
    $$('[data-rall]').forEach(b => b.addEventListener('click', () => { const p = session.queue[session.i]; session.scores = p.rubric.map(() => +b.dataset.rall); paintScores(); }));
    on('#end', 'click', () => { if (session.kind === 'test' && session.next?.length && !current()) { const n = session.next; newSession('probe', n, { probe: true, label: 'Transfer probe', scores: [] }); } else endSession(); });
    on('#undo', 'click', undo);
    on('#now', 'click', () => { session.queue.push(...dueLearning(60 * 60000).filter(x => !session.facts || isFacts(x)).sort((a, b) => ST[a.id].due - ST[b.id].due)); render(); });
    const ta = $('#answer');
    if (ta) {
      ta.addEventListener('input', e => { markInput(); session.answer = e.target.value; const r = $('#reveal'); if (r && session.kind === 'probe') r.disabled = !session.answer.trim(); });
      ta.addEventListener('keydown', e => { if (e.key === 'Enter' && (e.ctrlKey || e.metaKey) && session.answer.trim()) { e.preventDefault(); reveal(); } });
      if (matchMedia('(pointer:fine)').matches) setTimeout(() => ta.focus({ preventScroll: true }), 30);
    }
    on('#reveal', 'click', reveal);
    on('#mic', 'click', toggleDictation);
    bindGrade();
    $$('.chk[data-i]').forEach(el => {
      const tog = () => {
        const i = +el.dataset.i; session.got.has(i) ? session.got.delete(i) : session.got.add(i);
        el.classList.toggle('got', session.got.has(i)); el.setAttribute('aria-checked', session.got.has(i));
        const gb = $('.gradebar'), h = $('.hint'); if (h) h.remove();
        if (gb) { gb.outerHTML = gradeBar(current()); bindGrade(); }
      };
      el.addEventListener('click', tog);
      el.addEventListener('keydown', e => { if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); tog(); } });
    });
    // probe
    $$('[data-r]').forEach(b => b.addEventListener('click', () => { session.scores[+b.dataset.r] = +b.dataset.v; paintScores(); }));
    on('#psave', 'click', () => {
      const p = session.queue[session.i];
      const ev = logEvent({ k: 'probe', c: p.id, t: now(), sc: session.scores.slice(), a: session.answer.slice(0, 1500), du: now() - session.t0 });
      session.undo.push({ ev, i: session.i });
      session.i++; Object.assign(session, { phase: 'front', t0: now(), lat: 0, answer: '', scores: [] }); render();
    });
  }
  if (v === 'facts') {
    bindAreas();
    on('#fq', 'input', e => { factQ = e.target.value; const l = $('#flist'); l.innerHTML = factList(); bindRows(l); bindAreas(); typeset(l); });
  }
  if (v === 'browse') {
    on('#q', 'input', e => { browseQ = e.target.value; const pos = e.target.selectionStart; render(); const q = $('#q'); q.focus(); q.setSelectionRange(pos, pos); });
    $$('[data-f]').forEach(b => b.addEventListener('click', () => { browseF = b.dataset.f; render(); }));
  }
  if (v === 'browse' || v === 'settings') $$('[data-card]').forEach(el => el.addEventListener('click', () => cardDialog(el.dataset.card)));
  if (v === 'settings') {
    $$('[data-k]').forEach(inp => inp.addEventListener('change', () => {
      const k = inp.dataset.k; let val = inp.type === 'number' ? +inp.value : inp.value;
      if (k === 'retCore' || k === 'retWide') val = Math.min(0.92, Math.max(0.75, val));
      M.settings[k] = val; M.settings.u = now(); govCache.key = ''; markDirty('meta'); rebuild(); toast('Saved');
    }));
    on('#mode', 'change', e => { M.mode = { m: e.target.value, u: now(), since: today() }; markDirty('meta'); });
    on('#prset', 'change', e => { M.settings.practice = e.target.checked ? 1 : 0; M.settings.u = now(); markDirty('meta'); refreshGate(); });
    on('#zhset', 'change', e => { M.settings.zh = e.target.checked ? 1 : 0; M.settings.u = now(); markDirty('meta'); });
    on('#export', 'click', () => saveFile('math-memory-backup-' + dayKey(today()) + '.json', JSON.stringify({ M, L })));
    on('#anki', 'click', () => saveFile('math-memory-anki.tsv', ankiTSV()));
    on('#import', 'click', importDialog);
    on('#copyflags', 'click', copyRepairs);
  }
}
function bindGrade() {
  const c = current(); if (!c || session.kind === 'probe') return;
  const go = (sel, miss) => { const b = $(sel); if (b) b.addEventListener('click', () => { session.misses = miss(); if (session.kind === 'triage' && !session.misses.size) session.triOverride = true; commitAndNext(); }); };
  const all = () => new Set(c.back.map((b, i) => i));
  go('#gmiss', all); go('#ggot', () => new Set());
  go('#gnext', () => session.dk ? all() : new Set([...all()].filter(i => !session.got.has(i))));
}
function paintScores() {
  const p = session.queue[session.i], n = session.queue.length;
  $$('[data-r]').forEach(b => b.classList.toggle('on', session.scores[+b.dataset.r] === +b.dataset.v));
  const scored = session.scores.filter(x => x !== undefined).length, left = p.rubric.length - scored, btn = $('#psave');
  if (btn) { btn.disabled = left > 0; btn.textContent = left ? `Score ${left} more line${left === 1 ? '' : 's'}` : (session.i + 1 < n ? 'Save · next question' : 'Save'); }
}
document.addEventListener('keydown', e => {
  const sheet = $('.modal'); if (sheet) { if (e.key === 'Escape') sheet.remove(); return; }
  if (!session || location.hash !== '#review') return;
  const inText = /TEXTAREA|INPUT/.test(document.activeElement?.tagName) || ((e.key === 'Enter' || e.key === ' ') && document.activeElement?.tagName === 'BUTTON');
  if (session.phase === 'lesson' && !inText && e.key === 'Enter' && document.activeElement?.tagName !== 'SUMMARY') { e.preventDefault(); $('#lgot')?.click(); }
  else if (session.phase === 'back' && !inText) {
    if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); (session.kind === 'probe' ? $('#psave') : $('#gnext'))?.click(); }
    else if (e.key === 'ArrowLeft') $('#gmiss')?.click();
    else if (e.key === 'ArrowRight') $('#ggot')?.click();
    else if (/^[1-9]$/.test(e.key)) { $$('.chk[data-i]')[+e.key - 1]?.click(); }
    else if (e.key === 'u' || e.key === 'z') undo();
  } else if (session.phase === 'front' && !inText && (e.key === ' ' || e.key === 'Enter')) { e.preventDefault(); markInput(); reveal(); }
});

/* ---------------- tests, packs, exports ---------------- */
function startTest() {
  const mature = D.cards.filter(c => ST[c.id]?.state === 'review' && ST[c.id].s >= 21 && active(c.id));
  const cards = shuffle(mature).slice(0, 10), tr = transferDue();
  if (!cards.length && !tr.length) { toast('Nothing to test yet: no mature cards and no transfer probes due. Come back in a few weeks.'); return; }
  if (!cards.length) { newSession('probe', tr, { probe: true, label: 'Transfer probe', scores: [] }); return; }
  newSession('test', cards, { next: tr });
}
function copySessionPack() {
  const t = today(), two = now() - 14 * F.DAY;
  const units = D.units.filter(u => unitOpen(u.id) && M.units[u.id].at > two - 14 * F.DAY).map(u => `${u.id} ${u.title}`);
  const lapsed = D.cards.filter(c => ST[c.id]?.lapseT?.length).sort((a, b) => ST[b.id].lapseT.length - ST[a.id].lapseT.length).slice(0, 15);
  const mature = shuffle(D.cards.filter(c => ST[c.id]?.state === 'review' && ST[c.id].s >= 21)).slice(0, 5);
  const probes = probeEvents().filter(e => e.t > now() - 7 * F.DAY);
  const flags = Object.entries(M.flags).filter(([, v]) => !v.done);
  const text = `WEEKLY COLLEAGUE SESSION (PLAN.md §9). You are a sharp research colleague in theoretical neuroscience / ML theory at a whiteboard. Ask ONE question at a time and wait for my answer. Push back, ask "why?", correct briefly. Do not lecture.
Script, ~20 min, 70% recent units / 30% older:
1. Cold open (3 min): three "state X precisely" prompts, 20 s each. Score hypotheses, conclusion, constants.
2. Chain (6 min): walk one hub across fields, interrupting with "why?" at each link.
3. Rapid estimates (5 min): six one-liners with fresh numbers, 30 s each.
4. Role-play (6 min): as a lab member, make a claim; I name the math and one caveat.
5. Close (2 min): score 0–2 per item per pillar (recall / connect / estimate); re-grade my cold-probe answers below; propose at most 5 card additions or rewrites (in different wording from the probes).

Recent units: ${units.join('; ') || '(none)'}
Most-lapsed cards: ${lapsed.map(c => `[${c.type}] ${c.front.replace(/\s+/g, ' ').slice(0, 140)}`).join(' | ') || '(none yet)'}
Random mature cards: ${mature.map(c => `[${c.type}] ${c.front.replace(/\s+/g, ' ').slice(0, 140)}`).join(' | ') || '(none yet)'}
This week's probe answers (my self-scores in brackets):
${probes.map(e => { const p = probeById[e.c]; return `- Q: ${p.q.replace(/\s+/g, ' ')}\n  Model: ${p.answer.replace(/\s+/g, ' ')}\n  Mine: ${(e.a || '').replace(/\s+/g, ' ')} [${(e.sc || []).join(',')}]`; }).join('\n') || '(none)'}
Open flags: ${flags.map(([id, v]) => `${id}: ${v.text}`).join(' | ') || '(none)'}`;
  copyText(text, 'Session pack copied. Paste it into a new Claude chat.');
}
function copyRepairs() {
  const open = Object.entries(M.flags).filter(([, v]) => !v.done);
  const leeches = D.cards.filter(c => ST[c.id]?.leech);
  const slow = D.cards.filter(isSlow);
  const lines = [`Please repair these cards in my math-memory decks (PLAN.md §11.2: diagnose too big / interference / missing prerequisite / never understood / not worth it). Keep card ids stable; bump rev on content changes.`];
  if (open.length) lines.push('Flags:', ...open.map(([id, v]) => `- ${id}: ${v.text || '(no note)'}`));
  if (leeches.length) lines.push('Leeches (auto-suspended):', ...leeches.map(c => `- ${c.id} (my last answers: ${allEvents().filter(e => e.c === c.id && e.k === 'rev' && e.g === 1).slice(-3).map(e => JSON.stringify(e.a || '')).join(', ')})`));
  if (slow.length) lines.push('Slow (correct but over the time threshold 3× in a row):', ...slow.map(c => `- ${c.id}`));
  if (lines.length === 1) { toast('Nothing to repair right now.'); return; }
  copyText(lines.join('\n'), 'Repair list copied. Paste it into your chat with Claude.');
}
function ankiTSV() {
  const strip = s => String(s || '').replace(/\t/g, ' ').replace(/\n/g, '<br>');
  return D.cards.map(c => [c.id, strip(c.front), strip(c.back.map(b => (b.d ? '(detail) ' : '') + b.t).join('<br>') + (c.extra ? '<br><br>' + c.extra : '')), c.unit + ' ' + c.pillar + ' ' + c.type].join('\t')).join('\n');
}
async function saveFile(name, data) {
  if (downloads) { try { await downloads.save({ filename: name, data }); return; } catch (e) { if (e?.code !== 'not_granted') console.warn(e); } }
  if (window.OFFLINE_APP) {
    const file = new File([data], name, { type: name.endsWith('.json') ? 'application/json' : 'text/plain' });
    if (matchMedia('(pointer:coarse)').matches && navigator.canShare?.({ files: [file] })) { try { await navigator.share({ files: [file] }); return; } catch (e) { if (e?.name === 'AbortError') return; } }
    const a = document.createElement('a'); a.href = URL.createObjectURL(file); a.download = name; document.body.append(a); a.click(); a.remove(); setTimeout(() => URL.revokeObjectURL(a.href), 60000);
    toast('Backup saved.'); return;
  }
  copyText(data, 'Copied to clipboard (file saving is not available here).');
}
function copyText(text, ok) {
  navigator.clipboard.writeText(text).then(() => toast(ok), () => modal(`<h3 style="margin-top:0">Copy this</h3><textarea style="min-height:260px">${esc(text)}</textarea><div class="row" style="margin-top:10px"><button class="btn" data-close>Close</button></div>`));
}

/* ---------------- dialogs ---------------- */
function toast(msg) { const t = document.createElement('div'); t.className = 'toast'; t.textContent = msg; document.body.appendChild(t); setTimeout(() => t.remove(), 3400); }
function modal(html, onMount) {
  const m = document.createElement('div'); m.className = 'modal'; m.innerHTML = `<div role="dialog">${html}</div>`;
  m.addEventListener('click', e => { if (e.target === m || e.target.hasAttribute('data-close')) m.remove(); });
  document.body.appendChild(m); onMount && onMount(m); typeset(m); return m;
}
function flagDialog(id) {
  const f = M.flags[id];
  modal(`<h3 style="margin-top:0">Report a problem</h3><p class="mute">What is wrong with this card?</p>
    <textarea id="ft">${esc(f && !f.done ? f.text : '')}</textarea><div class="row" style="margin-top:10px"><button class="btn primary" id="fs">Save</button>${f && !f.done ? '<button class="btn ghost" id="fr">Remove report</button>' : ''}<button class="btn ghost" data-close>Cancel</button></div>`, m => {
    $('#fs', m).onclick = () => { M.flags[id] = { text: $('#ft', m).value.trim(), at: now(), u: now() }; markDirty('meta'); m.remove(); render(); };
    const r = $('#fr', m); if (r) r.onclick = () => { M.flags[id] = { ...M.flags[id], done: true, u: now() }; markDirty('meta'); m.remove(); render(); };
  });
}
function rephraseDialog(id) {
  const c = byId[id];
  modal(`<h3 style="margin-top:0">Rephrase the prompt</h3><p class="small mute">Your own wording is easier to retrieve. This changes only how the front reads to you; your history is kept.</p>
    <textarea id="rt">${esc(M.rephrase[id]?.text || c.front)}</textarea><div class="row" style="margin-top:10px"><button class="btn primary" id="rs">Save</button>${M.rephrase[id] ? '<button class="btn ghost" id="rr">Use the original</button>' : ''}<button class="btn ghost" data-close>Cancel</button></div>`, m => {
    $('#rs', m).onclick = () => { M.rephrase[id] = { text: $('#rt', m).value.trim(), u: now() }; markDirty('meta'); m.remove(); render(); };
    const r = $('#rr', m); if (r) r.onclick = () => { M.rephrase[id] = { text: '', u: now() }; markDirty('meta'); m.remove(); render(); };
  });
}
function cardDialog(id) {
  const c = byId[id]; if (!c) { flagDialog(id); return; }
  const s = ST[id], n = noteById[c.note];
  const retireOK = s && allEvents().filter(e => e.c === id && e.k === 'rev' && e.g >= 2).length >= 3;
  modal(`<div class="sheethead"><b>${md(n?.title || '')}</b><button class="ico" data-close aria-label="Close">✕</button></div>
    <div class="q">${md(M.rephrase[id]?.text || c.front)}</div><div class="ans">${c.back.map(b => `<div class="al it">${md(b.t)}</div>`).join('')}${c.extra ? `<p class="extra">${md(c.extra)}</p>` : ''}</div>
    <details><summary>Full statement</summary><div class="stmt">${md(n?.statement)}</div><p class="small mute">Source: ${srcLine(n) || '—'}</p></details>
    <p class="small mute">${s && s.state !== 'new' ? `Next review ${new Date(s.due).toLocaleDateString()}${s.leech ? ' · paused: missed too often' : s.susp ? ' · paused' : ''}` : 'Not started'}${M.flags[id] && !M.flags[id].done ? `<br>Flag: ${esc(M.flags[id].text)}` : ''}</p>
    <div class="links"><button class="lnk" id="cf">Report a problem</button>${s && s.state !== 'new' ? `<button class="lnk" id="cs">${s.susp ? 'Resume' : 'Pause'}</button><button class="lnk" id="cr">Start over</button>` : ''}${retireOK && !s.retired ? '<button class="lnk" id="cret">Never ask again</button>' : ''}</div>`, m => {
    $('#cf', m).onclick = () => { m.remove(); flagDialog(id); };
    const ev = k => () => { logEvent({ k, c: id, r: c.rev || 1, t: now() }); rebuild(); m.remove(); render(); };
    const sb = $('#cs', m); if (sb) sb.onclick = ev(s.susp ? 'unsusp' : 'susp');
    const rb = $('#cr', m); if (rb) rb.onclick = ev('reset');
    const tb = $('#cret', m); if (tb) tb.onclick = ev('retire');
  });
}
function importDialog() {
  modal(`<h3 style="margin-top:0">Restore from backup</h3><p class="small mute">Choose a backup file, or paste one. It is added to your progress; nothing is lost.</p><input type="file" id="ifile" accept=".json,application/json,text/plain" aria-label="Backup file"><textarea id="it" aria-label="Backup text"></textarea>
    <div class="row" style="margin-top:10px"><button class="btn primary" id="ig">Merge backup</button><button class="btn ghost" data-close>Cancel</button></div>`, m => {
    $('#ifile', m).onchange = async e => { const f = e.target.files[0]; if (f) $('#it', m).value = await f.text(); };
    $('#ig', m).onclick = () => {
      try { const o = JSON.parse($('#it', m).value); mergeMeta(o.M); for (const [k, rows] of Object.entries(o.L || {})) { mergeDay(k, rows); dirty.logs.add(k); } markDirty('meta'); rebuild(); m.remove(); render(); toast('Backup merged.'); }
      catch (e) { toast('That is not a valid backup.'); }
    };
  });
}
async function askClaude(c, el) {
  if (!sample) return;
  el.classList.remove('hidden'); el.textContent = 'Thinking…'; let out = '';
  try {
    const n = noteById[c.note];
    const prompt = `Explain this flashcard to a student who has forgotten most of the basics and may not know the notation. Assume nothing beyond school algebra. First say in plain words what each symbol means, then the idea, then one tiny example with small numbers. At most 180 words in simple English, then a 2-sentence summary in Traditional Chinese (Taiwan). Plain text, TeX in $...$.\nCard: ${c.front}\nAnswer: ${c.back.map(b => b.t).join(' ; ')}\nNote: ${n?.statement || ''}`;
    await sample(prompt, { modelTier: 'default', onText: ({ text }) => { out = text; el.textContent = text; } });
    if (out) { el.innerHTML = md(out); typeset(el); }
  } catch (e) { el.textContent = e?.code === 'not_granted' ? 'Asking Claude was not allowed.' : 'Claude is unavailable right now.'; if (e?.code === 'not_granted') sample = null; }
}
let listening = false;
function toggleDictation() {
  if (!dictation) return;
  if (listening) { dictation.stop().catch(() => {}); return; }
  markInput();
  dictation.onFinal(({ text }) => { if (!session) return; session.answer = (session.answer ? session.answer + ' ' : '') + text; const ta = $('#answer'); if (ta) ta.value = session.answer; const r = $('#reveal'); if (r && session.kind === 'probe') r.disabled = !session.answer.trim(); });
  dictation.onState(({ state }) => { listening = state === 'listening'; const b = $('#mic'); if (b) b.textContent = listening ? 'Stop' : 'Speak'; });
  dictation.start().catch(e => { if (e?.code === 'not_granted') { dictation = null; render(); } });
}

/* ---------------- boot ---------------- */
async function boot() {
  loadLocal();
  try { const r = await fetch('decks.json', { cache: 'no-cache' }); D = await r.json(); }
  catch (e) { $('#view').innerHTML = '<h2>Could not load the cards</h2><p class="mute">decks.json is missing or invalid.</p>'; return; }
  D.cards.forEach(c => byId[c.id] = c); D.notes.forEach(n => noteById[n.id] = n); D.units.forEach(u => unitById[u.id] = u); (D.probes || []).forEach(p => probeById[p.id] = p);
  rebuild();
  if (location.hash === '#review') location.hash = '#today';
  render(); connect();
}
boot();
}
