// Checks only the support/Buchstab candidates used by the final coefficient.
'use strict';
const fs=require('node:fs'),cp=require('node:child_process'),path=require('node:path');
const get=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8'));
const S=get('engines_exact.json'), proofs=get('proof_cells.json'), cfg=get('settings.json'),waves=get('switched.json');
for(const [k,v] of Object.entries(S))if(typeof v==='string')S['exact'+k]=v;
for(const a of Object.keys(waves)){S['swtab'+a]=JSON.stringify(waves[a].baseline);S['sweep'+a]=waves[a].sweep;}
S.cfg19=cfg;
const load=k=>S[k];
const make=function source(a,n,ts){const cf=load('cfg19')[n], [step,box,depth,lp,ndiv,ds,ref]=cf; const map={"fast":"region","nest":"nested","all":"allregion","plus":"plusregion","deep":"allregion","grow":"widthregion","union":"allregion"};const raw=load('exact'+map[n]).replace('for(let t=START;t<END;t+=steps[0])','for(let t of TS)');let sw=load('swupp');if(n!=='fast'&&n!=='nest'){const alt=load('sweep'+a).map(p=>p[0]);sw=sw.replace('return old','if(l>=26000&&h<=32000){const z='+JSON.stringify(alt)+',i=fl(l-26000,200),j=fl(h-1-26000,200);if(j<z.length)old=Math.max(old,Math.min(...z.slice(i,j+1)))}return old')}
return load(n==='union'?'exactubase':'exactbase')+load(n==='union'?'ulp':'lp')+load('exactdelta')+sw+raw+'const TS='+JSON.stringify(ts)+',REF=61000,CDEP=3,BOX='+JSON.stringify(box)+',LPDEP='+lp+',NDIV='+ndiv+',SB=400,SWT='+JSON.stringify(JSON.parse(load('swtab'+a)).map(p=>p[0]))+';run('+a+','+JSON.stringify(step)+','+depth+','+JSON.stringify(ds)+');';};
const limit=Number(process.argv[2]||3);
if(!Number.isInteger(limit)||limit<1||limit>32)throw Error('workers must be in [1,32]');
const jobs=[];
for(const [a,rows] of Object.entries(proofs)){
 const groups={};for(const [name,t,step,v] of rows)(groups[name]??=[]).push([t,v]);
 for(const [name,ts] of Object.entries(groups)){
  ts.sort((p,q)=>p[0]-q[0]);
  for(let j=0;j<ts.length;j+=20)jobs.push([a,name,ts.slice(j,j+20)]);
 }
}
let count=0,idx=0;
async function worker(){while(idx<jobs.length){
 const [a,name,rows]=jobs[idx++],src=make(Number(a),name,rows.map(r=>r[0]));
 const out=await new Promise((res,rej)=>{const child=cp.spawn(process.execPath,['-']);let s='',err='';child.stdout.on('data',b=>s+=b);child.stderr.on('data',b=>err+=b);child.on('error',rej);child.on('close',c=>c?rej(Error(err)):res(s));child.stdin.end(src)});
 const vs=JSON.parse(out);if(vs.length!==rows.length||vs.some((v,j)=>v!==rows[j][1]))throw Error('Mismatch '+[a,name,rows[0][0]]);
 count+=rows.length;
}}
Promise.all(Array.from({length:limit},worker)).then(()=>console.log(count,'exact support cell witnesses replayed')).catch(e=>{console.error(e);process.exitCode=1});
