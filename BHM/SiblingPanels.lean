import BHM.TreeBoundary

namespace IHMS2.Real
open Supply Marked Copies Link Cell

variable {P Q R : Site} {T : Canvas} {x y z w h i k j m n : Nat} {a b : Rank} {A : Group}

theorem sortedCons {xs : List Site} (t : ∀ Q ∈ xs, orderSite Q P)
    (d : Seq.Nonincreasing orderSite xs) : Seq.Nonincreasing orderSite (P::xs) := by
  intro i j l hi hj
  cases i with
  | zero =>
    cases j with
    | zero => exact .inl rfl
    | succ j => exact t _ (List.getElem_mem (by simpa using hj : j < xs.length))
  | succ i =>
    cases j with
    | zero => omega
    | succ j => exact d i j (by omega) (by simpa using hi) (by simpa using hj)

structure Panel (P : Site) (F : Nat → Prop) (n : Nat) : Prop where
  width : 0 < P.E.m
  bound : ∀ x, F x → 0 < P.E.len x ∧ x + P.E.len x ≤ n
  next : ∀ x, F x → x + P.E.len x < n → F (x + P.E.len x)
  compare : ∀ x y, F x → F y → x < y → orderSite (P.atPos y) (P.atPos x)

theorem Panel.blocks {F : Nat → Prop} (p : Panel P F n)
    (t : i+k = n) (start : i < n → F i) :
    ∃ xs, (∀ Q ∈ xs, ∃ x, i ≤ x ∧ F x ∧ Q = P.atPos x) ∧
      Seq.Nonincreasing orderSite xs ∧ stack xs = span P.T P.E.m i k := by
  induction k using Nat.strongRecOn generalizing i with
  | ind k ih =>
    rcases Nat.eq_zero_or_pos k with rfl|a
    · refine ⟨[],by simp,?_,by simp [span,line,stack]⟩
      intro j y _ u;simp at u
    have v := start (by omega)
    obtain ⟨s,l⟩ := p.bound i v
    obtain ⟨xs,mem,sort,join⟩ := ih (k-P.E.len i) (by omega) (i:=i+P.E.len i)
      (by omega) (p.next i v)
    refine ⟨P.atPos i::xs,?_,sortedCons ?_ sort,?_⟩
    · intro Q g
      rcases List.mem_cons.mp g with e|e
      · exact ⟨i,Nat.le_refl _,v,e⟩
      obtain ⟨x,u,h,r⟩ := mem Q e
      exact ⟨x,by omega,h,r⟩
    · intro Q e
      obtain ⟨x,u,h,rfl⟩ := mem Q e
      exact p.compare i x v h (by omega)
    rw [stack,join,rawValue]
    have d := spanAdd p.width P.T i (P.E.len i) (k-P.E.len i)
    rw [show P.E.len i + (k-P.E.len i) = k by omega] at d
    exact d.symm

def Kid (P : Site) (x : Nat) := P.on 1 x ∧ Edge (cols P.T) 1 P.r x

theorem Geometry.interval (g : Geometry h P) (v : P.on 1 x) (y) :
    (P.atPos x).on 1 y ↔ x ≤ y ∧ y < x + P.E.len x := by
  obtain ⟨u,_,d⟩ := g.get
  exact (paintOn _ u _ _).symm.trans (d.tree ((paintOn _ _ _ _).mpr v) _)

theorem Geometry.home (g : Geometry h P) : P.on 1 P.r :=
  g.first.2.2.lower g.first.1

theorem Geometry.fit (g : Geometry h P) (x) :
    P.on 1 x ↔ P.r ≤ x ∧ x < P.r + P.E.len P.r := g.interval g.home _

theorem Geometry.window (g : Geometry h P) (v : P.on 1 x) :
    0 < P.E.len x ∧ x + P.E.len x ≤ P.r + P.E.len P.r := by
  have start := ((g.interval v x).mp v.next).2
  have l := (g.fit _).mp (v.down ((g.interval v (x+P.E.len x-1)).mpr ⟨by omega,by omega⟩))
  omega

theorem Geometry.next (g : Geometry h P) (v : Kid P x)
    (endPt : x + P.E.len x < P.r + P.E.len P.r) : Kid P (x+P.E.len x) := by
  have kr := v.2.2.1
  have p := (g.fit _).mpr ⟨by omega,endPt⟩
  have start := (g.window v.1).1
  refine ⟨p,p.2.1,by omega,?_⟩
  rintro z ⟨q,b⟩ l
  have onZ := p.between q b
  have t : (P.atPos z).on 1 (x+P.E.len x) := ⟨onZ.next.1,q,p.2.2⟩
  rcases Nat.lt_or_ge z x with zlt|zge
  · have u := (g.interval onZ _).mp t
    have y := (g.interval onZ x).mpr ⟨by omega,by omega⟩
    exact v.2.2.2 z ⟨y.2.1,b⟩ zlt
  have d := ((g.interval v.1 _).mp (((g.interval v.1 z).mpr ⟨zge,l⟩).down t)).2
  omega

theorem kidDepth (g : Geometry h P) (v : Kid P x) : P.T 0 x = num 1 := by
  obtain ⟨u,p,d⟩ := g.get
  have a := d.up (p.active.lower p.low) v.1.2.2 (by rw [keyPaint];exact v.2)
  rw [keyPaint] at a
  have l : P.T 0 P.r = num 0 := g.base p.low
  apply colsNum
  rw [a];simp [cols,l]

theorem leftOrder (e : ¬ side.lt (value P) (value Q)) : orderSite Q P :=
  Classical.byContradiction fun n => e (side.rev.mp n)

theorem Geometry.siblings (g : Geometry h P) (s : Kid P x) (t : Kid P y) (l : x < y) :
    orderSite (P.atPos y) (P.atPos x) := by
  apply leftOrder
  obtain ⟨u,⟨d,_⟩,r⟩ := (g.both (reading (value (P.atPos x)) (value (P.atPos y)))).get
  rw [← r.1,paintValue,paintValue]
  apply d.sorted ((paintOn _ _ _ _).mpr s.1) ((paintOn _ _ _ _).mpr t.1) l
  rw [keyPaint,s.2.pastEq,t.2.pastEq]

theorem Geometry.kids (g : Geometry h P) :
    ∃ xs, (∀ Q ∈ xs, ∃ x, Kid P x ∧ Q = P.atPos x) ∧
      Seq.Nonincreasing orderSite xs ∧ stack xs = rest P := by
  have d : Panel P (Kid P) (P.r+P.E.len P.r) :=
    ⟨Nat.lt_of_lt_of_le g.first.1 g.first.2.1,fun _ s => g.window s.1,
      fun _ => g.next,fun _ _ => g.siblings⟩
  have b : P.r+1 < P.r+P.E.len P.r → Kid P (P.r+1) := by
    intro l
    have v := (g.fit _).mpr ⟨by omega,l⟩
    exact ⟨v,v.2.1,by omega,fun z p u => by have := p.2;omega⟩
  obtain ⟨xs,m,s,v⟩ := d.blocks (k:=P.E.len P.r-1) (by have := g.len;omega) b
  exact ⟨xs,fun Q e => by obtain ⟨x,_,r⟩ := m Q e;exact ⟨x,r⟩,s,v⟩

#print axioms Geometry.kids
#print axioms Panel.blocks

theorem parentLe (p : Domain m 1 P) (q : Domain m 1 Q) (c : label m P = label m Q)
    (d : side.le (rest P) (rest Q)) : ord P Q := by
  have v := (labelEq p.1.geo q.1.geo p.2 q.2).mp c
  apply (p.1.geo.ordEq q.1.geo).mpr
  unfold orderSite;rw [p.1.geo.split p.2,q.1.geo.split q.2,v]
  exact d.elim (fun z => .inl (by rw [z])) (fun z => .inr ((appendStrict _ _ _).mpr z))

/-- Bottom recovery may independently thin by the entire column.
    Its conclusion, unlike the Step invariant, does not mention colors. -/
noncomputable def fullRootLayer (m : Nat) : Layer Site Token (Label m) :=
  { layer m 1 with colors := colors m }

theorem bottom (m) : (fullRootLayer m).Bottom := by
  constructor
  intro f mem
  have d : ∀ i, Domain m 1 (f i) := mem
  let xs i := (d i).1.geo.kids.choose
  have parts (i) := (d i).1.geo.kids.choose_spec
  obtain ⟨a,s,b,first,high⟩ := firstAbove (fun i => (f i).a)
  have batch (i) : Batch m 1 a (xs i) := by
    intro Q e
    obtain ⟨x,p,rfl⟩ := (parts i).1 Q e
    exact ⟨⟨(d i).1.start p.1,(d i).2,kidDepth (P:=f i) (x:=x) (d i).1.geo p⟩,high i⟩
  refine ⟨fun i => (xs i).map (firstTree s b),fun i =>
    first.sorted (batch i) (parts i).2.1,?_,?_⟩
  · intro i Q e
    obtain ⟨P,p,rfl⟩ := List.mem_map.mp e
    have t := first.draw (batch i P p)
    obtain ⟨x,v,rfl⟩ := (parts i).1 P p
    exact ⟨x,v.1,v.2,t⟩
  intro i j c z
  apply parentLe (d i) (d j) c
  rw [← (parts i).2.2,← (parts j).2.2]
  exact first.reflect (batch i) (batch j) z

theorem recover (m h) (l : 0 < h) : (layer m h).Recover := by
  induction h with
  | zero => omega
  | succ h ih =>
    rcases Nat.eq_zero_or_pos h with rfl|t
    · exact Layer.bottom (fullRootLayer m) (bottom m)
    exact Layer.up _ _ (upStep m t) (ih t)

theorem sound (m h) (l : 0 < h) (u : h ≤ m) : Well ord (Actual m h) := by
  suffices ∀ n i, i+n = m → 0 < i → (layer m i).Sound from
    this (m-h) h (by omega) l
  intro n
  induction n with
  | zero =>
    intro i e v
    rw [Nat.add_zero] at e
    subst i
    exact Layer.finalSound _ (lastRow m) (recover m m v)
  | succ n ih =>
    intro i e v
    exact Layer.down _ _ (downStep (by omega)) (recover m i v) (ih (i+1) (by omega) (by omega))

#print axioms bottom
#print axioms recover
#print axioms sound
end IHMS2.Real
