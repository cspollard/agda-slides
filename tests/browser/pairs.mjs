// Drives the rendered "It Just Takes Two" deck (`make pairs`): structure, the numbers its plots and
// tables show, loops, reveal steps, and that every slide fits the canvas.
//
// usage: node pairs.mjs [outdir [deck]]   (default: ../../out, deck `pairs`;
// `pairs-local` is the build with a local copy of reveal.js)
// Set CHROME to override the browser binary.

import { chromium } from 'playwright-core';
import path from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const here = path.dirname(fileURLToPath(import.meta.url));
const out = path.resolve(process.argv[2] ?? path.join(here, '..', '..', 'out'));
const chrome = process.env.CHROME
  ?? '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome';

let failures = 0;
function check(name, ok, detail = '') {
  console.log(`${ok ? 'ok  ' : 'FAIL'} ${name}${ok ? '' : `  (${detail})`}`);
  if (!ok) failures++;
}
const eq = (name, got, want) => check(name, JSON.stringify(got) === JSON.stringify(want), `got ${JSON.stringify(got)}, want ${JSON.stringify(want)}`);

const browser = await chromium.launch({ executablePath: chrome, headless: true });
const page = await browser.newPage({ viewport: { width: 1280, height: 720 } });
const errors = [];
page.on('pageerror', e => errors.push(e.message));
page.on('requestfailed', r => errors.push('request failed: ' + r.url()));
page.on('response', r => { if (r.status() >= 400) errors.push(`${r.status()} ${r.url()}`); });
page.on('console', m => { if (m.type() === 'error') errors.push(m.text()); });
const deck = process.argv[3] ?? 'pairs';
console.log(`deck: ${deck}`);
await page.goto(pathToFileURL(path.join(out, deck, 'index.html')).href);
await page.waitForSelector('.reveal.ready');
const ev = f => page.evaluate(f);
const go = async i => { await page.evaluate(n => Reveal.slide(n), i); };
const wait = ms => page.waitForTimeout(ms);

const slides = 36;   // 25, the discussion, ten backups
const titles = await ev(() => Reveal.getHorizontalSlides().map(s => s.querySelector('h1, h2').textContent));
const at = t => titles.findIndex(x => x.startsWith(t));

console.log('-- structure');
eq('slides', titles.length, slides);
eq('first slide is the title', titles[0], 'It Just Takes Two');
eq('slide 25 closes the talk, 26 is the discussion', [titles[24], titles[25]], ['Two events are enough to learn what to average', 'Discussion']);
eq('ten backups, in order', titles.slice(26).map(t => t.split(' ')[0]), Array.from({ length: 10 }, (_, i) => `B${i + 1}`));
eq('deck script ran (reveal configured)', await ev(() => Reveal.getConfig().center), false);
eq('reveal.js came from the expected place', await ev(() => Array.from(document.scripts).some(s => s.src.includes('reveal.js@6.0.2/')) ? 'cdn' : 'local'), deck === 'pairs' ? 'cdn' : 'local');
eq('every slide has notes', await ev(() => Reveal.getHorizontalSlides().filter(s => !s.querySelector('aside.notes')).length), 0);
eq('no formula failed', await ev(() => document.querySelectorAll('.katex-error').length), 0);
eq('no markup left unread', await ev(() => Reveal.getHorizontalSlides().filter(s => /\*\*|%[mit]/.test(s.textContent)).length), 0);
eq('math on the equation slides', await page.evaluate(is => is.map(i => Reveal.getHorizontalSlides()[i].querySelectorAll('.headline .katex').length > 0), [3, 5, 9, 10, 11, 16]), Array(6).fill(true));
check('plots are styled', await ev(() => getComputedStyle(document.querySelector('#d-digits .plot-line.plot-s1')).stroke === 'rgb(44, 90, 138)'));

console.log('-- numbers');
const text = i => page.evaluate(i => Reveal.getHorizontalSlides()[i].textContent, i);
const compute = await text(at('The wall is gone'));
check('compute: the GPU-hours of the paper', ['8.8', '202', '47', '3,119'].every(n => compute.includes(n)), compute);
eq('compute: bars as high as log₁₀ of the hours', await ev(() =>
  Array.from(document.querySelectorAll('#d-compute :is(rect.b1, rect.b2)')).map(e => +e.getAttribute('height')).sort((a, b) => a - b)),
  [8.8, 47, 202, 3119].map(v => Math.round(90 * Math.log10(v))));
eq('digits: 7 set sizes on each curve', await ev(() => ['1', '3'].map(k => document.querySelector(`#d-digits path.plot-dot.plot-s${k}`).getAttribute('d').split('M').length - 1)), [7, 7]);

console.log('-- point pairs (a loop)');
{
  const id = 'hero-title-frames';
  await go(0); await wait(300);
  const seen = new Set();
  for (let k = 0; k < 12; k++) { seen.add(await page.evaluate(id => +(document.getElementById(id).dataset.phase || 0), id)); await wait(150); }
  check('the pairs move', seen.size >= 5, [...seen].join(','));
  const xs = await page.evaluate(id => { const a = document.getElementById(id); const at = t => { a._show(t); return Array.from(a.querySelectorAll(':scope > .frame circle')).map(c => +c.getAttribute('cx')); }; const r = [at(0), at(20), at(63.99)]; a._show(0); return r; }, id);
  check('the loop closes (the end runs into the start) and the pairs have moved by tick 20',
        xs[0].every((x, k) => Math.abs(x - xs[2][k]) < 1) && xs[0].some((x, k) => Math.abs(x - xs[1][k]) > 5), '');
  eq('26 pairs of two dots', await page.evaluate(id => document.querySelectorAll(`#${id} > .frame circle`).length, id), 52);
}

console.log('-- marching arrows (a loop)');
const cur = id => page.evaluate(id => +(document.getElementById(id).dataset.phase || 0), id);
{
  const id = 'd-pipeline-frames';
  await go(at('So learn from')); await wait(300);
  const seen = new Set();
  for (let k = 0; k < 16; k++) { seen.add(Math.floor(await cur(id))); await wait(60); }
  check('the loop visits several of its 8 frames', seen.size >= 4 && [...seen].every(f => f >= 0 && f < 8), [...seen].join(','));
  await go(0); await wait(100);
  const frozen = await cur(id); await wait(400);
  eq('it stands still while the slide is not shown', await cur(id), frozen);
}

console.log('-- reveal steps');
const press = async ms => { await ev(() => Reveal.nextFragment()); await wait(ms); };
const lit = id => page.evaluate(id => document.querySelectorAll(`#${id} > .frame .node.on`).length, id);
const steps = async (title, n, count) => {
  await go(at(title)); await wait(300);
  const seen = [await count()];
  for (let i = 0; i < n; i++) { await press(400); seen.push(await count()); }
  return seen;
};
eq('fits: each step adds a curve to the density', await steps('With enough averaged', 3, () => ev(() =>
  document.querySelectorAll('#d-bumpy-frames > .frame polyline.plot-line').length)), [0, 1, 2, 3].map(n => n * 2));   // a curve and its legend
eq('pipeline: each step lights the next stage', await steps('Train small', 3, () => lit('d-stages-frames')), [0, 1, 1, 1]);
const phase = await cur('d-stages-frames'); await wait(250);
check('pipeline: the loop runs under the steps', await cur('d-stages-frames') !== phase);
eq('proof sketch: the chain builds up', await steps('B2', 3, () => lit('d-chain-frames')), [0, 1, 2, 3]);

console.log('-- layout');
const outside = [];
await ev(() => Reveal.configure({ transition: 'none' }));   // measure slides at rest
for (let i = 0; i < slides; i++) {
  await go(i); await wait(60);
  outside.push(...await page.evaluate(i => {
    const s = Reveal.getCurrentSlide(), c = document.querySelector('.slides').getBoundingClientRect(), k = Reveal.getScale();
    return Array.from(s.querySelectorAll('h1, h2, p, li, table, svg text, .katex-html'))
      .filter(e => !e.closest('aside, .hero-bg, .frame[hidden]')).map(e => [e, e.getBoundingClientRect()])
      .filter(([, r]) => r.width && (r.right > c.left + 1280 * k + 2 || r.bottom > c.top + 720 * k + 2 || r.left < c.left - 2 || r.top < c.top - 2))
      .map(([e]) => `${i + 1}: ${e.textContent.slice(0, 40)}`);
  }, i));
}
eq('nothing leaves the canvas', outside, []);
check('title slide links the paper', await ev(() => !!Reveal.getHorizontalSlides()[0].querySelector('a[href="https://arxiv.org/abs/2605.07972"]')));

eq('no page errors or failed loads', errors, []);
await browser.close();
console.log(failures === 0 ? 'all deck tests passed' : `${failures} failure(s)`);
process.exit(failures === 0 ? 0 : 1);
