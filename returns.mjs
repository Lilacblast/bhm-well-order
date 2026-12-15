import { BM, BHM, format } from './bm-bhm-loader.mjs';
import {pathToFileURL} from 'node:url';

export function pointers(m) {
    const P = [];
    for (const col of m) {
        const row = [];
        let p = P.length - 1;
        for (let j = 0; j < col.length; j++) {
            while (p >= 0 && m[p][j] >= col[j]) p = j ? P[p][j-1] : p - 1;
            if (col[j] !== (m[p]?.[j] ?? -1) + 1) throw Error('noncanonical ' + format(m));
            row.push(p);
        }
        P.push(row);
    }
    return P;
}

// Trace after its zeroth column. External parents compare below every internal parent.
export function compareAt(P,h,x,y,gate = -1) {
    const height=P[0].length;
    for(let i=0; ;i++) {
        if (i+x>=P.length || i+y>=P.length) return Math.sign(y-x);
        for(let j=i?0:h; j<height; j++) {
            const a=P[x+i][j], b=P[y+i][j];
            const u=a<x?a-P.length:a-x;
            const v=i+y===gate && j>=h ? (j===h?0:-1-P.length) : b<y?b-P.length:b-y;
            if(u!==v) return Math.sign(u-v);
        }
        if(i+y===gate) return 1;
    }
}

export function prior(P,h,p) {
    const a=[];
    for(let x=h?P[p][h-1]:p-1;x>P[p][h];x=h?P[x][h-1]:x-1)
        if(P[x][h]===P[p][h]) a.push(x);
    return a;
}

export function inspect(m, stats, verify=false) {
    const P=pointers(m);
    for(let p=1;p<m.length;p++)for(let h=0;h<m[0].length;h++){
        const a=prior(P,h,p);
        if(!a.length)continue;
        const s=a[0];
        let z=s;
        for(let i=1;i<a.length && compareAt(P,h,a[i],s,p)>=0;i++)z=a[i];
        stats.tests++;
        if (m[z].slice(h+1).some((v,j)=>v!==m[p][h+1+j]))stats.mixed++;
        const cmp=compareAt(P,h,z,p);
        let actual;
        if(verify || cmp<0){
            const high=m.slice(0,p).concat([m[p].map((v,j)=>j<h?v:j===h?v+1:0)]);
            const out=BHM.FS(high,Math.ceil((m.length-p)/(p-z)));
            actual={high:format(high),out:format(out),ok:BM.compare(out,m)>=0};
            if((cmp>=0)!==actual.ok) return {kind:'trace',m:format(m),p,h,s,z,a,actual};
        }
        if(cmp<0)return {kind:'barrier',m:format(m),p,h,s,z,a,actual};
    }
}

export function run(cap=4000,maxWidth=28,heights=5,verify=250) {
    const q=[],seen=new Set(),stats={processed:0,tests:0,mixed:0};
    function add(m,via){
        if(m.length>maxWidth || !m.length || q.length>=cap)return;
        const key=format(m);
        if(!seen.has(key)){seen.add(key);q.push({m,via});}
    }
    for(let i=0;i<heights;i++)add(BHM.FS(BM.INFINITY(),i),[i]);
    for(const {m,via} of q){
        const bad=inspect(m,stats,stats.processed<verify);
        stats.processed++;
        if(bad)return {...stats,bad,via};
        if(q.length<cap)for(let j=0;j<=3;j++)add(BHM.FS(m,j),[...via,j]);
    }
    return stats;
}
if(process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href)
    console.log(JSON.stringify(run(...process.argv.slice(2).map(Number))));
