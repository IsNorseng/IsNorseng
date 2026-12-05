// Exact integer game for small budgets. q and owner use binary heap indices.
'use strict';
const [d, K, C] = process.argv.slice(2).map(Number);
const n = 2**(d+1)-1;
const memo = new Map();
const child = v => 2*v+1;
const parent = v => (v-1)>>1;
function below(a,b) {
  while (b>a) b=parent(b);
  return b===a;
}
const comparable=Array.from({length:n},(_,a)=>Array.from({length:n},(_,b)=>below(a,b)||below(b,a)));
function canon(q,w) {
  const slots = Array(n).fill(0);
  w.forEach((v,x)=>slots[v]|=1<<x);
  function go(v) {
    if (!q[v] && !slots[v] && v!==0) return '';
    let kids=[];
    if (child(v)<n) kids=[go(child(v)),go(child(v)+1)].sort();
    return '('+q[v]+'.'+slots[v]+kids.join(',')+')';
  }
  return go(0);
}
function win(q,w) {
  const key=canon(q,w);
  if (memo.has(key)) return memo.get(key);
  const representatives=new Set();
  for (let v=n-1;v>=1;v--) {
    const p=parent(v),sib=(v%2?v+1:v-1);
    if(q[v]+q[sib]>=q[p]) continue;
    const Q=q.slice(); Q[v]++;
    const reqkey=canon(Q,w);
    if(representatives.has(reqkey))continue;
    representatives.add(reqkey);
    let ok=false;
    for (let x=0;x+Q[v]<=C;x++){
      const W=w.slice();
      if(!W.slice(x,x+Q[v]).every(a=>comparable[a][v]))continue;
      for(let y=x;y<x+Q[v];y++) if(below(W[y],v)) W[y]=v;
      if(win(Q,W)){ok=true;break;}
    }
    if(!ok){memo.set(key,false);return false;}
  }
  memo.set(key,true);return true;
}
const q=Array(n).fill(0);q[0]=K;
console.log({d,K,C,win:win(q,Array(C).fill(0)),states:memo.size});
