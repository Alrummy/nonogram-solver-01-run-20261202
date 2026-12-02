const fs = require('node:fs');
const path = require('node:path');

const inputRoot = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const outDir = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

function parseClue(s) {
  const t = s.trim();
  if (t === '0' || t === '') return [];
  return t.split(/\s+/).map(Number);
}

function readPuzzle(file) {
  const lines = fs.readFileSync(file, 'utf8').trim().split(/\r?\n/);
  const [w, h] = lines[0].trim().split(/\s+/).map(Number);
  if (!(w > 0 && h > 0) || lines.length < 1 + h + w) throw new Error('malformed puzzle');
  const rows = lines.slice(1, 1 + h).map(parseClue);
  const cols = lines.slice(1 + h, 1 + h + w).map(parseClue);
  return { w, h, rows, cols };
}

function makeAutomaton(clue) {
  const offsets = new Int32Array(clue.length + 1); let n = 0;
  for (let i=0;i<clue.length;i++){offsets[i]=n;n+=clue[i]+1;} offsets[clue.length]=n++;
  const z=new Int32Array(n).fill(-1),o=new Int32Array(n).fill(-1),accept=new Uint8Array(n);
  for(let j=0;j<clue.length;j++) for(let r=0;r<=clue[j];r++){let s=offsets[j]+r;if(!r){z[s]=s;o[s]=s+1;}else if(r<clue[j])o[s]=s+1;else z[s]=offsets[j+1];}
  z[offsets[clue.length]]=offsets[clue.length]; accept[offsets[clue.length]]=1;
  if(clue.length)accept[offsets[clue.length-1]+clue[clue.length-1]]=1;
  return {z,o,accept,n};
}
function solveLine(line, clue, a) {
 const n=line.length,S=a.n, f=Array.from({length:n+1},()=>new Float64Array(S)),b=Array.from({length:n+1},()=>new Float64Array(S)); f[0][0]=1;
 for(let p=0;p<n;p++)for(let s=0;s<S;s++)if(f[p][s]){let z=a.z[s],o=a.o[s];if(line[p]!==1&&z>=0)f[p+1][z]+=f[p][s];if(line[p]!==2&&o>=0)f[p+1][o]+=f[p][s];}
 let total=0;for(let s=0;s<S;s++)if(a.accept[s]){b[n][s]=1;total+=f[n][s];} if(!total)return null;
 for(let p=n-1;p>=0;p--)for(let s=0;s<S;s++){let z=a.z[s],o=a.o[s];if(line[p]!==1&&z>=0)b[p][s]+=b[p+1][z];if(line[p]!==2&&o>=0)b[p][s]+=b[p+1][o];}
 let forced=0,bp=-1,bs=-1;
 for(let p=0;p<n;p++)if(!line[p]){let c0=0,c1=0;for(let s=0;s<S;s++)if(f[p][s]){let z=a.z[s],o=a.o[s];if(z>=0)c0+=f[p][s]*b[p+1][z];if(o>=0)c1+=f[p][s]*b[p+1][o];}if(!c0){line[p]=1;forced++;}else if(!c1){line[p]=2;forced++;}else{const score=Math.min(c0,c1)/total;if(score>bs){bp=p;bs=score;}}}
 return {forced,ways:total,branchPos:bp,branchBalance:bs};
}

function verify(grid, w, h, rows, cols) {
  function runs(values) {
    const out = []; let run = 0;
    for (const v of values) { if (v === 1) run++; else if (run) { out.push(run); run = 0; } }
    if (run) out.push(run);
    return out;
  }
  for (let y = 0; y < h; y++) {
    const a = grid.subarray(y * w, (y + 1) * w), r = runs(a), c = rows[y];
    if (r.length !== c.length || r.some((x, i) => x !== c[i])) return false;
  }
  for (let x = 0; x < w; x++) {
    const a = new Int8Array(h); for (let y = 0; y < h; y++) a[y] = grid[y * w + x];
    const r = runs(a), c = cols[x];
    if (r.length !== c.length || r.some((v, i) => v !== c[i])) return false;
  }
  return true;
}

function solvePuzzle(puz) {
  const { w, h, rows, cols } = puz;
  const clues = rows.concat(cols), lengths = new Int32Array(clues.length);
  const autos = clues.map((c, i) => { lengths[i] = i < h ? w : h; return makeAutomaton(c); });
  const area = w * h, cap = Math.max(2000000, area * 3000);
  let work = 0, exhausted = false, best = new Int8Array(area), bestKnown = -1;
  const lineWorkLimit = 30000000; let lineWork = 0;

  function remember(g) {
    let known = 0; for (let i = 0; i < area; i++) if (g[i]) known++;
    if (known > bestKnown) { bestKnown = known; best = g.slice(); }
  }
  function propagate(g) {
    const queued = new Uint8Array(clues.length);
    let arr = new Int32Array(clues.length * 2 + 8), head = 0, tail = 0;
    function push(id) {
      if (queued[id]) return;
      if (tail === arr.length) { const b = new Int32Array(arr.length * 2); b.set(arr); arr = b; }
      arr[tail++] = id; queued[id] = 1;
    }
    for (let i = 0; i < clues.length; i++) push(i);
    while (head < tail) {
      if (work >= cap || lineWork >= lineWorkLimit) { exhausted = true; remember(g); return false; }
      const id = arr[head++]; queued[id] = 0; work++;
      const n = lengths[id], line = new Int8Array(n);
      lineWork += n * autos[id].n;
      if (lineWork >= lineWorkLimit) { exhausted = true; remember(g); return false; }
      if (id < h) line.set(g.subarray(id * w, id * w + w));
      else { const x = id - h; for (let y = 0; y < h; y++) line[y] = g[y * w + x]; }
      const lineResult = solveLine(line, clues[id], autos[id]);
      if (lineResult === null) return false;
      if (lineResult.forced) {
        for (let p = 0; p < n; p++) {
          const value = line[p];
          if (id < h) {
            const at = id * w + p;
            if (g[at] !== value) { g[at] = value; push(h + p); }
          } else {
            const at = p * w + id - h;
            if (g[at] !== value) { g[at] = value; push(at % w); }
          }
        }
      }
    }
    remember(g);
    return true;
  }

  function search(g) {
    if (exhausted) return null;
    if (work >= cap) { exhausted = true; remember(g); return null; }
    work++; remember(g);
    if (!propagate(g)) return null;
    let bestId = -1, bestPos = -1, bestBalance = -1, bestWays = Infinity;
    for (let id = 0; id < clues.length; id++) {
      if (lineWork >= lineWorkLimit) { exhausted = true; remember(g); return null; }
      const n = lengths[id]; let unknown = 0; const line = new Int8Array(n);
      lineWork += n * autos[id].n;
      if (lineWork >= lineWorkLimit) { exhausted = true; remember(g); return null; }
      if (id < h) line.set(g.subarray(id * w, id * w + w));
      else { const x = id - h; for (let y = 0; y < h; y++) line[y] = g[y * w + x]; }
      for (let p = 0; p < n; p++) if (!line[p]) unknown++;
      if (!unknown) continue;
      const lr = solveLine(line, clues[id], autos[id]);
      if (lr === null) return null;
      if (!lr.forced && lr.branchPos >= 0 && (bestId < 0 || lr.ways < bestWays || (lr.ways === bestWays && lr.branchBalance > bestBalance))) {
        bestWays = lr.ways; bestBalance = lr.branchBalance; bestPos = id < h ? id * w + lr.branchPos : lr.branchPos * w + id - h; bestId = id;
      }
    }
    if (bestId < 0) return verify(g, w, h, rows, cols) ? g : null;
    for (const val of [1, 2]) {
      if (exhausted) break;
      const child = g.slice(); child[bestPos] = val;
      const result = search(child);
      if (result) return result;
    }
    return null;
  }

  let result = search(new Int8Array(area));
  if (!result || !verify(result, w, h, rows, cols)) result = best;
  // This entry's angle: brute-force the picture when deduction gets stumped.
  const chars = new Array(h);
  for (let y = 0; y < h; y++) {
    let s = ''; for (let x = 0; x < w; x++) s += result[y * w + x] === 1 ? '#' : '.';
    chars[y] = s;
  }
  return { text: chars.join('\n') + '\n', solved: verify(result, w, h, rows, cols), work };
}

fs.mkdirSync(outDir, { recursive: true });
const ids = fs.readdirSync(inputRoot, { withFileTypes: true }).filter(e => e.isDirectory()).map(e => e.name).sort();
for (const id of ids) {
  const puzzle = readPuzzle(path.join(inputRoot, id, 'puzzle.txt'));
  const result = solvePuzzle(puzzle);
  const dir = path.join(outDir, id);
  fs.mkdirSync(dir, { recursive: true });
  fs.writeFileSync(path.join(dir, 'solution.txt'), result.text, 'utf8');
  console.log(`${id} ${result.solved ? 'solved' : 'fallback'} work=${result.work}`);
}
