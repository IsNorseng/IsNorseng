// node hierarchy-fan-sat.cjs <cadical executable> <certificate directory>
// Generates DIMACS for two rational, branching depth-two request histories,
// independently checks satisfying assignments and positive-hint LRAT proofs.
const fs = require('node:fs');
const path = require('node:path');
const assert = require('node:assert/strict');
const {spawnSync} = require('node:child_process');
const [solver, out] = process.argv.slice(2);
if (!solver || !out) throw new Error('Supply a CaDiCaL executable and output directory.');
fs.mkdirSync(out, {recursive: true});
const paths = ['0', '00', '01', '1']; // P, A, B, Q. Root has integer budget 4.
const node = (q, ...children) => ({q, children});
const forks = {
  fan: node([2,1,1,1], node([3,2,1,1]), node([3,1,2,1]), node([2,1,1,2])),
  nested: node([2,1,1,0],
    node([2,1,1,2]), node([4,3,1,0]), node([4,1,3,0]),
    node([3,2,1,0], node([3,2,1,1]), node([4,2,2,0])),
    node([3,1,2,0], node([3,1,2,1]), node([4,2,2,0]))),
};

function encode(tree, cells) {
  const clauses = [], placements = [];
  let vars = 0;
  function visit(state, prev, history) {
    assert(state.q[0] + state.q[3] <= 4 && state.q[1] + state.q[2] <= state.q[0]);
    state.q.forEach((len, i) => {
      assert(len >= prev[i]);
      if (len === prev[i]) return; // can retain the earlier interval
      const ids = Array.from({length: cells - len + 1}, () => ++vars);
      clauses.push(ids);
      for (let a = 0; a < ids.length; a++) {
        for (let b = 0; b < a; b++) clauses.push([-ids[a], -ids[b]]);
      }
      placements.push({history, path: paths[i], len, ids});
    });
    state.children.forEach((child, index) => visit(child, state.q, history + '/' + index));
  }
  visit(tree, [0,0,0,0], 'root');
  for (let i = 0; i < placements.length; i++) {
    for (let j = 0; j < i; j++) {
      const a = placements[i], b = placements[j];
      if (!(a.history + '/').startsWith(b.history + '/')) continue;
      if (a.path.startsWith(b.path) || b.path.startsWith(a.path)) continue;
      for (let x = 0; x < a.ids.length; x++) {
        for (let y = 0; y < b.ids.length; y++) {
          if (x < y + b.len && y < x + a.len) clauses.push([-a.ids[x], -b.ids[y]]);
        }
      }
    }
  }
  return {vars, clauses};
}

function checkLRAT(clauses, proof) {
  const db = new Map(clauses.map((c, i) => [i + 1, c]));
  let finalEmpty = false;
  for (const line of proof.trim().split(/\r?\n/)) {
    const words = line.trim().split(/\s+/);
    if (words[1] === 'd') {
      for (const w of words.slice(2, -1)) db.delete(Number(w));
      continue;
    }
    const ns = words.map(Number), newId = ns[0], sep = ns.indexOf(0, 1);
    assert(sep >= 1 && ns.at(-1) === 0 && !db.has(newId));
    const conclusion = ns.slice(1, sep), hints = ns.slice(sep + 1, -1);
    const values = new Set(conclusion.map(lit => -lit));
    let conflict = false;
    for (const id of hints) {
      assert(id > 0 && db.has(id) && !conflict, 'expected positive RUP hint');
      const old = db.get(id);
      assert(!old.some(lit => values.has(lit)), 'hint already satisfied');
      const open = old.filter(lit => !values.has(-lit));
      assert(open.length <= 1, 'hint not unit or conflicting');
      if (open.length === 1) values.add(open[0]);
      else conflict = true;
    }
    assert(conflict);
    db.set(newId, conclusion);
    if (conclusion.length === 0) finalEmpty = true;
  }
  assert(finalEmpty, 'empty clause missing');
}

for (const [name, tree] of Object.entries(forks)) {
  const threshold = name === 'fan' ? 5 : 6;
  for (const c of [threshold-1, threshold]) {
    const {vars, clauses} = encode(tree, c);
    const base = path.join(out, name + '-' + c);
    fs.writeFileSync(base + '.cnf', 'p cnf ' + vars + ' ' + clauses.length + '\n' +
      clauses.map(cl => cl.join(' ') + ' 0').join('\n') + '\n');
    const answer = spawnSync(solver, ['--plain', '--lrat', '--no-binary', '-q',
      base + '.cnf', base + '.lrat'], {encoding: 'utf8'});
    if (answer.error) throw answer.error;
    const sat = c === threshold;
    assert.equal(answer.status, sat ? 10 : 20, answer.stdout + answer.stderr);
    if (sat) {
      const values = new Set(answer.stdout.split(/\r?\n/).filter(l => l.startsWith('v '))
        .flatMap(l => l.slice(2).trim().split(/\s+/).map(Number)).filter(Boolean));
      assert(clauses.every(clause => clause.some(lit => values.has(lit))));
      for (let i = 1; i <= vars; i++) assert(values.has(i) !== values.has(-i));
      fs.writeFileSync(base + '.model', answer.stdout);
    } else checkLRAT(clauses, fs.readFileSync(base + '.lrat', 'utf8'));
    console.log(name, c, vars+' vars', clauses.length+' clauses', sat ? 'SAT model checked' : 'UNSAT proof checked');
  }
}
