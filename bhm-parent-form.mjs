// Source provenance: existing BHM parent-form implementation; these two exports are copied verbatim.
// The command-line checker and its unrelated tracing dependencies are intentionally omitted.
import { BM } from './bm-bhm-loader.mjs';

export function parentForm(m,kind='BHM') {
    const end=m.length-1,height=m[0]?.length??0;
    const P=BM.parents(BM.normalize(m)).map(c=>Array.from({length:height},(_,y)=>c[y]??-1));
    let h=height-1;
    while(h>=0&&!m[end]?.[h])h--;
    if(h<0)return{P,h,root:-1,trial:()=>[],out:()=>m.slice(0,-1)};
    const q=P[P[end][h]]?.[h]??-1,rawRoots=[];
    for(let r=h?P[end][h-1]:end-1;r>q;r=h?P[r][h-1]:r-1)
        if(P[r][h]===q)rawRoots.push(r);
    let roots=rawRoots;
    if(kind==='IHMS') {
        if(h===0)roots=rawRoots.slice(0,1);
        else {
            let lowest=Infinity;
            roots=rawRoots.filter(r=>{
                const active=m[r].filter(Boolean).length;
                if(active>lowest)return false;
                lowest=active;return true;
            });
        }
    }
    function trial(r) {
        const width=end-r;
        const tail=[P[r].map((p,y)=>y<h?P[end][y]:p)];
        for(let x=r+1;x<=end;x++)tail.push(P[x].map(p=>p<r?p:p+width));
        return P.slice(0,end).concat(tail);
    }
    function cmp(a,b) {
        for(let x=0;x<Math.min(a.length,b.length);x++)for(let y=0;y<height;y++)
            if(a[x][y]!==b[x][y])return Math.sign(a[x][y]-b[x][y]);
        return Math.sign(a.length-b.length);
    }
    const base=trial(roots[0]);
    let k=roots.findIndex(r=>cmp(trial(r),base)<0);
    if(k<0)k=roots.length;
    const root=roots[k-1],width=end-root;
    function out(n) {
        const parents=P.slice(0,end);
        for(let copy=1;copy<=n;copy++)for(let x=root;x<end;x++) {
            parents.push(P[x].map((p,y)=>x===root
                ? y<h?P[end][y]+(copy-1)*width:p
                : p<root?p:p+copy*width));
        }
        return fromParents(parents);
    }
    return{P,h,rawRoots,roots,root,trial,out};
}

export function fromParents(P) {
    const m=[];
    for(const ps of P)m.push(ps.map((p,y)=>p<0?0:m[p][y]+1));
    return BM.standardize(m);
}
