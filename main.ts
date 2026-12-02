// tiny-spreadsheet (SPEC.md) evaluator.
import fs from'node:fs';
const E=process.env,IN=E.MAKEFUN_INPUT_DIR??'/input',OUT=E.MAKEFUN_OUTPUT_DIR??'/output';
const ED={e:'#DIV/0!'},EA={e:'#VALUE!'},ER={e:'#REF!'},EN={e:'#N/A'},EU={e:'#NUM!'},EC={e:'#CIRC!'},EM={e:'#NAME?'};
const ie=v=>v!==null&&typeof v==='object'&&typeof v.e==='string';
const iN=v=>typeof v==='number',iS=v=>typeof v==='string',iB=v=>typeof v==='boolean';
const fin=x=>Number.isFinite(x)?x:EU;
const cst=s=>s.startsWith("'")?s.slice(1):s==='TRUE'?true:s==='FALSE'?false:/^-?\d+(\.\d+)?$/.test(s)?Number(s):s;
const NRE=/^\s*([+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?)\s*(%?)\s*$/;
// Coercions throw error values; cv catches them back into values at cell boundaries.
const tn=v=>{if(iN(v))return v;if(v===null)return 0;if(ie(v))throw v;if(iB(v))return v?1:0;const m=NRE.exec(v);if(m===null)throw EA;return+m[1]/(m[2]==='%'?100:1);};
const tt=v=>{if(ie(v))throw v;return iS(v)?v:v===null?'':iB(v)?(v?'TRUE':'FALSE'):v===0?'0':String(Number(v.toPrecision(15)));};
const tb=v=>{if(iB(v))return v;if(ie(v))throw v;if(v===null)return false;if(iN(v))return v!==0;const u=v.toUpperCase();if(u!=='TRUE'&&u!=='FALSE')throw EA;return u==='TRUE';};
const rk=v=>iN(v)?0:iS(v)?1:2;
const cmp=(a,b)=>{if(a===null||b===null){if(a===b)return 0;if(a===null)a=iN(b)?0:iS(b)?'':false;else b=iN(a)?0:iS(a)?'':false;}const x=rk(a),y=rk(b);if(x!==y)return x<y?-1:1;const p=x===1?a.toLowerCase():a-0,q=x===1?b.toLowerCase():b-0;return p<q?-1:p>q?1:0;};
// Dates use the platform UTC calendar; serial 0 = 30 Dec 1899.
const dfc=(y,m,d)=>{const t=new Date(0);t.setUTCFullYear(y,m-1,d);return t/86400000;};
const cfd=z=>{const t=new Date(z*86400000);return[t.getUTCFullYear(),t.getUTCMonth()+1,t.getUTCDate()];};
const EP=dfc(1899,12,30);
const TRE=/\s*(?:(\d+(?:\.\d+)?)|("(?:[^"]|"")*")|(\$?[A-Z]\$?[1-9]\d{0,2}(?::\$?[A-Z]\$?[1-9]\d{0,2})?)|([A-Za-z_][A-Za-z0-9_.]*)|(<>|<=|>=|[-+*/^&=<>%(),]))/gy;
const lex=src=>[...src.matchAll(TRE)];
const cref=s=>[s.charCodeAt(0)-64,+s.slice(1)];
// Trees: ['v',x] literal, ['r',c,r] ref, ['g',c1,r1,c2,r2] range, ['u',op,a], ['p',a], ['b',op,a,b], ['f',name,args].
const prs=src=>{const ts=lex(src);let p=0;const at=v=>ts[p]?.[5]===v;const lvl=(nx,ops)=>()=>{let a=nx();while(ops.includes(ts[p]?.[5])){const op=ts[p++][5];a=['b',op,a,nx()];}return a;};const prim=()=>{const t=ts[p++];if(t[1]!==undefined)return['v',+t[1]];if(t[2]!==undefined)return['v',t[2].slice(1,-1).replaceAll('""','"')];if(t[3]!==undefined){const[x,y]=t[3].replaceAll('$','').split(':');if(y===undefined)return['r',...cref(x)];const A=cref(x),B=cref(y);return['g',Math.min(A[0],B[0]),Math.min(A[1],B[1]),Math.max(A[0],B[0]),Math.max(A[1],B[1])];}if(t[4]!==undefined){const w=t[4].toUpperCase();if(at('(')){p++;const args=[];if(!at(')'))do{args.push(cmpL());}while(at(',')&&++p);p++;return['f',w,args];}if(w==='TRUE'||w==='FALSE')return['v',w==='TRUE'];return['v',EM];}const e=cmpL();p++;return e;};const un=()=>{if(at('-')||at('+'))return['u',ts[p++][5],un()];let a=prim();while(at('%')){p++;a=['p',a];}return a;};const cmpL=lvl(lvl(lvl(lvl(lvl(un,'^'),'*|/'),'+|-'),'&'),'|<>|<|>|<=|>='.slice(1));return cmpL();};
const solve=text=>{const cells=new Map(),forms=[];for(const line of text.split('\n')){if(line==='')continue;const tab=line.indexOf('\t'),ref=line.slice(0,tab),content=line.slice(tab+1);const cell={c:ref.charCodeAt(0)-64,r:+ref.slice(1),ref,f:content.startsWith('=')};if(cell.f){cell.a=prs(content.slice(1));forms.push(cell);}else cell.v=cst(content);cells.set(cell.r*32+cell.c,cell);}
for(const f of forms){const set=new Set();const wk=n=>{if(n[0]==='r'){const g=cells.get(n[2]*32+n[1]);if(g!==undefined&&g.f)set.add(g);}else if(n[0]==='g'){for(const g of forms)if(g.c>=n[1]&&g.c<=n[3]&&g.r>=n[2]&&g.r<=n[4])set.add(g);}else if(n[0]==='b'){wk(n[2]);wk(n[3]);}else if(n[0]==='u')wk(n[2]);else if(n[0]==='p')wk(n[1]);else if(n[0]==='f')for(const a of n[2])wk(a);};wk(f.a);f.d=[...set];}
const circ=new Set();for(const f of forms){const seen=new Set(),stack=[...f.d];while(stack.length){const x=stack.pop();if(x===f){circ.add(f);break;}if(!seen.has(x)){seen.add(x);for(const w of x.d)stack.push(w);}}}
const cv=(c,r)=>{const x=cells.get(r*32+c);if(x===undefined)return null;if(!x.f)return x.v;if(circ.has(x))return EC;if(x.v===undefined){try{x.v=ev(x.a)??0;}catch(e){x.v=e;}}return x.v;};
const rc=n=>n[0]==='g'?n:n[0]==='r'?[0,n[1],n[2],n[1],n[2]]:null;
const rcs=q=>{const o=[];for(let r=q[2];r<=q[4];r++)for(let c=q[1];c<=q[3];c++)o.push(cv(c,r));return o;};
const nums=args=>{const o=[];for(const a of args){const q=rc(a);if(q!==null)for(const v of rcs(q)){if(ie(v))throw v;if(iN(v))o.push(v);}else o.push(tn(ev(a)));}return o;};
const lk=(v,list,t)=>{let f=-1;for(let k=0;k<list.length;k++){const x=list[k];if(x===null||ie(x)||rk(x)!==rk(v))continue;const o=cmp(x,v);if(t===0){if(o===0)return k;}else if(t===1?o<=0:o>=0)f=k;else break;}return f;};
const wi=a=>Math.trunc(tn(ev(a)));
const W=(lo,hi,f)=>a=>a.length<lo||a.length>hi?EA:f(a);
const agg=(a,f)=>f(nums(a));
const sum=xs=>xs.reduce((s,x)=>s+x,0);
const ext=(xs,hi)=>xs.reduce((m,x)=>hi?(x>m?x:m):(x<m?x:m),xs.length?xs[0]:0);
const sd=(a,left)=>{const t=tt(ev(a[0]));const n=a.length===2?wi(a[1]):1;if(n<0)return EA;return left?t.slice(0,n):n===0?'':t.slice(-n);};
const dp=(a,k)=>{const n=Math.floor(tn(ev(a[0])));return n<61||n>2958465?EU:cfd(n+EP)[k];};
const lkF=(a,m)=>{const v=ev(a[0]);if(ie(v))throw v;if(v===null)return EN;const q=rc(a[1]);if(q===null)return EA;if(m){const t=a.length===3?Math.sign(wi(a[2])):1;if(q[2]!==q[4]&&q[1]!==q[3])return EN;const k=lk(v,rcs(q),t);return k<0?EN:k+1;}const col=wi(a[2]);const ap=a.length===4?tb(ev(a[3])):true;if(col<1)return EA;if(col>q[3]-q[1]+1)return ER;const k=lk(v,rcs([0,q[1],q[2],q[1],q[4]]),ap?1:0);return k<0?EN:cv(q[1]+col-1,q[2]+k);};
const F={SUM:a=>agg(a,xs=>fin(sum(xs))),AVERAGE:a=>agg(a,xs=>xs.length===0?ED:fin(sum(xs)/xs.length)),MIN:a=>agg(a,xs=>ext(xs,0)),MAX:a=>agg(a,xs=>ext(xs,1)),COUNT:a=>{let n=0;for(const g of a){const q=rc(g);if(q!==null){for(const v of rcs(q))if(iN(v))n++;continue;}const v=ev(g);n+=iN(v)||iB(v)||iS(v)&&NRE.test(v)?1:0;}return n;},IF:W(2,3,a=>tb(ev(a[0]))?ev(a[1]):a.length===3?ev(a[2]):false),VLOOKUP:W(3,4,a=>lkF(a,0)),MATCH:W(2,3,a=>lkF(a,1)),INDEX:W(2,3,a=>{const q=rc(a[0]);if(q===null)return EA;let row=wi(a[1]),col=1;if(a.length===3)col=wi(a[2]);else if(q[2]===q[4]&&q[3]>q[1]){col=row;row=1;}if(row<1||col<1)return EA;if(row>q[4]-q[2]+1||col>q[3]-q[1]+1)return ER;return cv(q[1]+col-1,q[2]+row-1);}),CONCAT:a=>{let s='';for(const g of a){const q=rc(g);for(const v of q!==null?rcs(q):[ev(g)])s+=tt(v);}return s;},LEFT:W(1,2,a=>sd(a,true)),RIGHT:W(1,2,a=>sd(a,false)),LEN:W(1,1,a=>tt(ev(a[0])).length),DATE:W(3,3,a=>{const[y,m,d]=a.map(wi);if(y<1900||y>9999)return EU;const mo=y*12+(m-1),yy=Math.floor(mo/12);const s=dfc(yy,mo%12+1,1)+(d-1)-EP;return s<61||s>2958465?EU:s;}),YEAR:W(1,1,a=>dp(a,0)),MONTH:W(1,1,a=>dp(a,1)),DAY:W(1,1,a=>dp(a,2))};
const EV={v:n=>n[1],r:n=>cv(n[1],n[2]),g:()=>EA,u:n=>n[1]==='+'?ev(n[2]):-tn(ev(n[2])),p:n=>tn(ev(n[1]))/100,f:n=>(F[n[1]]??(()=>EM))(n[2]),b:n=>bn(n[1],ev(n[2]),ev(n[3]))};
const ev=n=>EV[n[0]](n);
function bn(op,a,b){if(op==='&')return tt(a)+tt(b);if(!'+-*/^'.includes(op)){if(ie(a))throw a;if(ie(b))throw b;const o=cmp(a,b);return({'=':o===0,'<>':o!==0,'<':o<0,'>':o>0,'<=':o<=0,'>=':o>=0})[op];}const x=tn(a),y=tn(b);if(op==='/')return y===0?ED:fin(x/y);if(op==='^'){if(x===0&&y===0)return EU;if(x===0&&y<0)return ED;const p=Math.pow(x,y);return Number.isNaN(p)?EU:fin(p);}return fin(op==='+'?x+y:op==='-'?x-y:x*y);}
const lines=[];for(const cell of forms)lines.push(cell.ref+'\t'+fmt(cv(cell.c,cell.r)));return lines.length===0?'':lines.join('\n')+'\n';};
const fmt=v=>ie(v)?v.e:iB(v)?v?'TRUE':'FALSE':iS(v)?JSON.stringify(v):v===null?'0':String(v);
for(const id of fs.readdirSync(IN)){const p=OUT+'/'+id+'/values.txt';fs.mkdirSync(OUT+'/'+id,{recursive:true});fs.writeFileSync(p,solve(fs.readFileSync(IN+'/'+id+'/workbook.txt','utf8')));fs.chmodSync(p,420);}
