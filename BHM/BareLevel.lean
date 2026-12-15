import BHM.BareGeometry

namespace IHMS2.Real
open Supply Marked Copies Link Cell

variable {P Q R : Site} {T : Canvas} {x y z w h i k j m n : Nat} {a b : Rank} {A : Group}

theorem bareExit (p : (P.bare h).exit i x) (l : i < h) : P.exit i x := by
  have d := p.asGate []
  simp only [Site.bare,paintClear] at d
  have e : gate (keys (paint P.T [])) i P.r x := by
    change gate (keys (uncover (paint P.T []) h P.r)) i P.r x at d
    simpa only [gate,uncoverKey l,uncoverPath (Nat.le_of_lt l)] using d
  rw [keyPaint] at e
  exact ⟨p.1,p.2.1,e⟩

theorem barePull (l : P.r < x)
    (v : Project i a (((P.bare h).atPos x).bare i) Q) :
    Project i a ((P.atPos x).bare i) Q := by
  refine ⟨v.layout,v.root,?_⟩
  apply v.localFits.mono;intro u d
  simp only [Site.ctx,Site.bare,Site.atPos,paintClear] at d ⊢
  exact ((afterRoot (h:=h) (T:=paint P.T u) l).mask (spot x i)).fits d

theorem Level.bare (v : Level h P) : Level h (P.bare h) := by
  apply levelRule.mpr
  constructor
  · apply v.geo.mono;intro u d
    simp only [Site.bare,paintClear]
    exact ⟨uncoverStage d.1,uncoverShape d.1.low d.2⟩
  intro i lo hi x s n e l Q q
  have t := bareExit e hi
  have g : P.T i x = tag s n := by
    simpa [Site.bare,clear,spot,Nat.ne_of_lt t.1] using l
  exact v.paid lo hi t g Q ⟨q.1,q.2.choose,barePull t.1 q.2.choose_spec⟩

theorem Draw.bare (v : Draw h P Q) : Draw h (P.bare h) (Q.bare h) := by
  obtain ⟨q,a,t⟩ := v
  refine ⟨q.bare,a,?_⟩
  have d := t.unmask t.active
  unfold Site.bare;rw [t.root] at d ⊢;exact d

def span (T : Canvas) (m i n : Nat) := line (fun j => T (j%m) (i+j/m)) 0 (n*m)

theorem rawValue (P : Site) : value P = span P.T P.E.m P.r (P.E.len P.r) := by
  simp [value,cone,field,span]

theorem lineSplit (f : Nat → Cell) (i n k) :
    line f i (n+k) = line f i n ++ line f (i+n) k := by
  induction n generalizing i with
  | zero => simp [line]
  | succ n ih =>
    rw [Nat.succ_add,line,line,ih,List.cons_append,show i+1+n = i+(n+1) by omega]

theorem reindexLine {f g : Nat → Cell} (l : ∀ j, j < n → f (x+j) = g (y+j)) :
    line f x n = line g y n := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [line,line,show f x = g y from l 0 (by omega)]
    congr 1
    apply ih;intro j h
    rw [show x+1+j=x+(j+1) by omega,show y+1+j=y+(j+1) by omega]
    exact l _ (by omega)

theorem spanAdd (pos : 0 < m) (T i n k) :
    span T m i (n+k) = span T m i n ++ span T m (i+n) k := by
  unfold span;rw [Nat.add_mul,lineSplit]
  congr 1
  apply reindexLine;intro j _
  simp only [Nat.zero_add,Nat.mul_comm n m,Nat.mul_add_mod,Nat.add_assoc,Nat.mul_add_div pos]

theorem spanSingle (T m i) : span T m i 1 = line (fun j => T j i) 0 m := by
  unfold span;rw [Nat.one_mul]
  apply reindexLine;intro j e
  simp [Nat.mod_eq_of_lt e,Nat.div_eq_of_lt e]

#print axioms Level.bare
#print axioms Draw.bare
#print axioms spanAdd

def rest (P : Site) := span P.T P.E.m (P.r+1) (P.E.len P.r-1)

theorem Geometry.len (d : Geometry h P) : 0 < P.E.len P.r := by
  obtain ⟨_,v,l⟩ := d.get
  exact l.mass (v.active.lower v.low)

theorem Geometry.split (d : Geometry h P) (e : P.E.m = m) :
    value P = line (column P) 0 m ++ rest P := by
  have l := d.len
  have p := Nat.lt_of_lt_of_le d.first.1 d.first.2.1
  rw [rawValue,← e]
  have q := spanAdd p P.T P.r 1 (P.E.len P.r-1)
  rw [show 1+(P.E.len P.r-1) = P.E.len P.r by omega,spanSingle] at q
  exact q

theorem restBare (P : Site) (h) : rest (P.bare h) = rest P := by
  apply reindexLine
  intro j _
  simp [Site.bare,clear,spot]
  intro eq
  exact False.elim (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self P.r)
    (Nat.le_add_right _ _)) eq)

theorem appendStrict (l s t : Text) :
    side.lt (l++s) (l++t) ↔ side.lt s t := by
  induction l with
  | nil => exact Iff.rfl
  | cons x l ih =>
    constructor
    · intro k
      rcases k with e|q
      · exact False.elim (alphabet.irr _ e)
      exact ih.mp q.2
    exact fun k => .inr ⟨rfl,ih.mpr k⟩

theorem eraseRoot (d : Level h P) (q : Level h Q) (e : P.E.m = Q.E.m)
    (c : column P = column Q) : orderSite (P.bare h) (Q.bare h) ↔ orderSite P Q := by
  have z : column (P.bare h) = column (Q.bare h) := by
    funext j
    have l : P.T j P.r = Q.T j Q.r := congrFun c j
    simp only [column,Site.bare,clear,spot,l,eq_self,and_true,true_and]
  apply reverseLt
  rw [d.bare.geo.split e,q.bare.geo.split (m:=Q.E.m) rfl,d.geo.split e,q.geo.split rfl,z,c,
    restBare,restBare,appendStrict,appendStrict]

def MarkPool (m h : Nat) (P : Site) :=
  Domain m h P ∧ ∃ s n, column P h = tag s n ∧ book h s (P.bare h)

theorem markPoolWell (m h) : Well ord (MarkPool m h) := by
  apply (colors m).merge
  intro k f mem bad
  have d (i) : Domain m h (f i) := (mem i).1.1
  have same (i j) : column (f i) = column (f j) :=
    (labelEq (d i).1.geo (d j).1.geo (d i).2 (d j).2).mp ((mem i).2.trans (mem j).2.symm)
  obtain ⟨s,n,e,_⟩ := (mem 0).1.2
  apply bookWell h s (fun i => (f i).bare h)
  · intro i
    obtain ⟨t,l,g,r⟩ := (mem i).1.2
    rw [same i 0,e,Cell.tag.injEq] at g
    rw [g.1];exact r
  intro i j lt q
  apply bad _ _ lt
  apply ((d i).1.geo.ordEq (d j).1.geo).mpr
  exact (eraseRoot (d i).1 (d j).1 ((d i).2.trans (d j).2.symm) (same i j)).mp q

#print axioms eraseRoot
#print axioms markPoolWell
end IHMS2.Real
