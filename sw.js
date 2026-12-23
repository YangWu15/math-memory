/* Keeps a full copy of the app on the phone. Built by build_offline.py. */
const CACHE = 'math-memory-791eef33ae30';
const FILES = ["index.html", "app.js", "fsrs.js", "decks.json", "manifest.webmanifest", "icon-180.png", "icon-192.png", "icon-512.png"];
const MATHJAX = "https://cdnjs.cloudflare.com/ajax/libs/mathjax/3.2.2/es5/tex-svg.js", FONTS = "https://fonts.googleapis.com/css2?family=Inter:wght@400;500;600;700&family=Source+Serif+4:ital,opsz,wght@0,8..60,400;0,8..60,600;1,8..60,400&display=swap";
const good = async (cache, url, opt) => { const r = await fetch(url, opt); if (!r.ok) throw new Error(url + ' ' + r.status); await cache.put(url, r.clone()); return r; };
self.addEventListener('install', e => e.waitUntil((async () => {
  const c = await caches.open(CACHE);
  await Promise.all([...FILES.map(f => good(c, new URL(f, registration.scope).href, { cache: 'reload' })), good(c, MATHJAX, { mode: 'cors' })]);
  try {                                    // fonts are nice to have: without them the phone's own font is used
    const css = await (await good(c, FONTS, { mode: 'cors' })).text();
    const latin = css.split('/*').filter(b => /^\s*latin \*\//.test(b)).flatMap(b => b.match(/https:[^)]+/g) || []);
    await Promise.all([...new Set(latin)].map(u => good(c, u, { mode: 'cors' })));
  } catch (err) { console.warn('fonts', err); }
  await self.skipWaiting();
})()));
self.addEventListener('activate', e => e.waitUntil((async () => {
  for (const k of await caches.keys()) if (k.startsWith('math-memory-') && k !== CACHE) await caches.delete(k);
  await self.clients.claim();
})()));
self.addEventListener('fetch', e => {
  if (e.request.method !== 'GET') return;
  e.respondWith((async () => {
    const c = await caches.open(CACHE);
    const key = e.request.mode === 'navigate' ? new URL('index.html', registration.scope).href : e.request.url;
    return await c.match(key, { ignoreVary: true }) || fetch(e.request);
  })());
});
