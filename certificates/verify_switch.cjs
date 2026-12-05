'use strict';
const fs=require('node:fs'),path=require('node:path'),cp=require('node:child_process');
const get=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8')),S=get('engines_exact.json'),expected=get('switched.json');
for(const k of Object.keys(expected))for(const tag of ['baseline','extended','fine','alternate']){
 const a=Number(k),spec={
 baseline:[25000,400,40,61400,56800,200,29,[250,400,600],3,null,null],
 extended:[25000,200,50,60800,58400,200,21,[100,150,300,500],4,'[1,50,125,250,500]','for(let z=20500;z<=22250;z+=250)'],
 fine:[27000,250,14,61400,58100,125,33,[50,100,200,400],4,'[1,25,75,175,350,500,550]','for(let z=21000;z<=21600;z+=600)'],
 alternate:[27000,250,14,61400,58200,150,29,[100,175,300,450],4,'[1,50,100,250,400,500]','for(let z=21000;z<=21500;z+=500)']
 }[tag],[start,step,count,ref,lo,stride,levels,msh,depth,box,trial]=spec;
 let body=S.swdp;if(box)body=body.replace('[1,100,250,400,500]',box).replace('for(let z=19000;z<=25000;z+=500)',trial);
 const src=S[tag==='alternate'?'ubase':'base']+S[tag==='alternate'?'ulp':'lp']+S.delta+body+'const REF='+ref+';console.log(JSON.stringify(Array.from({length:'+count+'},(_,i)=>run('+[a,JSON.stringify(msh),depth,JSON.stringify([49985,...Array.from({length:levels},(_,i)=>lo+stride*i)])].join(',')+','+start+'+i*'+step+','+(start+step)+'+i*'+step+'))));';
 const result=JSON.parse(cp.execFileSync(process.execPath,['-'],{input:src,encoding:'utf8'}));
 if(JSON.stringify(result)!==JSON.stringify(expected[k][tag]))throw Error(k+' '+tag);
 console.log(k,tag,'verified');
}