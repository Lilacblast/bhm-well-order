import BHM.WorldBook

namespace IHMS2.Real
open Supply Marked Copies Link Cell

variable {P Q R : Site} {x y w h i k j : Nat} {a b : Rank} {s : Stamp} {u : Window}

/-- A promotion at the unchanged physical root, with a fresh name
and a possibly still higher output floor. -/
structure Change (h : Nat) (P : Site) (s : Stamp) (b : Rank) : Prop where
  geo : Geometry h P
  high : h < P.E.m
  ready : P.on (h+1) P.r
  fresh : pre P.a s.1
  next : before s.1 b

theorem Site.on.reg (m : P.on h x) (u : Window) : regular (paint P.T u) h P.r :=
  ((paintOn P u h x).mpr m).1

theorem Site.exit.asGate (m : P.exit h x) (u : Window) :
    gate (keys (paint P.T u)) h P.r x := by rw [keyPaint];exact m.2.2

theorem Change.exit (d : Change h P s b) (le : i ≤ h)
    (q : (P.lift h s b).exit i x) : P.exit i x := by
  have g := q.asGate []
  simp only [Site.lift,paintAdvance] at g
  have r : gate (keys (paint P.T [])) i P.r x := by
    rcases Nat.lt_or_eq_of_le le with e|rfl
    · exact (gateBelow e).mp g
    exact (gateAtRoot (d.ready.reg [] _ (by omega))).mp g
  rw [keyPaint] at r
  exact ⟨q.1,q.2.1,r⟩

theorem Change.pull (d : Change h P s b) (le : i ≤ h) (m : P.exit i w)
    (lo : cols P.T i w ≤ cols P.T i P.r)
    (v : Project i a (((P.lift h s b).atPos w).bare i) Q) :
    Project i a ((P.atPos w).bare i) Q := by
  refine ⟨v.layout,v.root,?_⟩
  apply d.geo.combine v.localFits
  intro u g q
  rw [ctxBareAt,ctxLift] at q
  rw [ctxBareAt]
  have base : regular (paint P.T u) i P.r := (d.ready.lower (by omega : i ≤ h+1)).reg u
  have e := stableSite (E:=P.E) g.1.origin (g.1.bound.higher (d.fresh.low u)) g.1.pad
    base m.1 le d.high (by rw [keyPaint];exact lo)
  have low : floor u P.a ≤ floor u b := (d.fresh.trans (.inr d.next)).le u
  exact ⟨Nat.le_trans low q.1,q.2.1,fun t z => q.2.2.1 t (e.zone ▸ z),e.pull q.2.2.2⟩

theorem resetNum (e : P.T i x = num k) : (P.atPos x).bare i = P.atPos x := by
  have d : clear P.T (spot x i) = P.T := by
    funext j z
    by_cases r : spot x i z j
    · rcases r with ⟨rfl,rfl⟩;simp [clear,e,expose]
    simp [clear,r]
  simp only [Site.bare,Site.atPos,d]

theorem Change.lower (d : Change h P s b) (low : i < h) (old : Paid i (Level i) P) :
    Paid i (Level i) (P.lift h s b) := by
  rintro w c p q e Q ⟨z,a,y⟩
  have o : P.T i w = tag c p := by simpa [Site.lift,advance,Nat.ne_of_lt low] using e
  have t := d.exit (Nat.le_of_lt low) q
  have l : cols P.T i w ≤ cols P.T i P.r := by simp [cols,o]
  exact old t o Q ⟨z,a,d.pull (Nat.le_of_lt low) t l y⟩

theorem Change.current (d : Change h P s b) (old : Paid h (Level h) P)
    (new : Payment h P s) : Paid h (Level h) (P.lift h s b) := by
  rintro w c p q e Q ⟨z,a,y⟩
  have t := d.exit (Nat.le_refl _) q
  simp only [Site.lift,advance,if_pos rfl,if_neg (Nat.ne_of_gt t.1),if_pos t.2.2] at e
  cases f : P.T h w with
  | star n => simp [f,raised] at e
  | tag v n =>
    have o : P.T h w = tag c p := by simp [← e,f,raised]
    have l : cols P.T h w ≤ cols P.T h P.r := by simp [cols,o]
    exact old t o Q ⟨z,a,d.pull (Nat.le_refl _) t l y⟩
  | num n =>
    by_cases u : n ≤ number (P.T h P.r)
    · simp [f,raised,u] at e;obtain ⟨rfl,rfl⟩ := e
      have l : cols P.T h w ≤ cols P.T h P.r := by
        have h0 := d.ready.1 h (by omega)
        cases v : P.T h P.r <;> simp [cols,f,v,number] at h0 u ⊢ <;> omega
      have r := d.pull (Nat.le_refl _) t l y
      rw [resetNum f] at r
      exact new ⟨w,⟨t,n,f,u⟩,z,a,r⟩
    simp [f,raised,u] at e

#print axioms Change.current
#print axioms Change.lower

theorem moreFloor {E : Layout} {U : Sheet} {c f r : Nat}
    (g : Stage geometryOnly E U c h r) (l : c ≤ f) :
    Stage geometryOnly E U f h r :=
  ⟨g.origin,g.bound.higher l,g.pad,g.fit,g.low,g.high,g.positive,g.sorted,
    g.laws,fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩

def Ready (h : Nat) (P : Site) := Ev fun u =>
  Law P.E (paint P.T u) h (support P.E (paint P.T u) (h+1) P.r)

theorem Change.charts (d : Change h P s b) (law : Ready h P) :
    Ev fun u =>
      (Stage geometryOnly P.E (paint (P.lift h s b).T u) (floor u b) (h+1) P.r ∧
        Shape P.E (paint (P.lift h s b).T u) P.r) ∧
      Fits P.E.m (h+1) (pos u s) (P.ctx u) ((P.lift h s b).ctx u) P.r := by
  apply (d.geo.both law).combine (Ev.see s)
  rintro u ⟨⟨f,t⟩,l⟩ e
  have hi := posLow e d.next
  have reg := d.ready.reg u
  obtain ⟨c,g⟩ := f.lift d.high reg l
    (fun _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ => trivial) (d.fresh.low u)
  rw [ctxLift];simp only [Site.lift,paintAdvance]
  exact ⟨⟨moreFloor c hi,t.moveShape reg⟩,g.1,Nat.le_of_lt hi,g.2.2⟩

theorem Change.result (d : Change h P s b) (f : Level h P)
    (law : Ready h P) (old : Paid h (Level h) P) (new : Payment h P s) :
    Level (h+1) (P.lift h s b) := by
  apply levelRule.mpr
  refine ⟨(d.charts law).mono (fun _ p => p.1),?_⟩
  intro i hi il
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ il) with l|rfl
  · exact d.lower l (f.paid hi l)
  exact d.current old new

def Bounded (P : Site) := Ev fun u => stocked (paint P.T u) (floor u P.a)

theorem Geometry.bounded (g : Geometry h P) : Bounded P :=
  g.mono fun _ v => v.1.bound

theorem Change.raise (d : Change h Q s b) (law : Ready h Q)
    (p : Project h a P Q) (g : Bounded P) :
    Project (h+1) a P (Q.lift h s b) := by
  refine ⟨p.layout,p.root,?_⟩
  apply (p.localFits.both g).combine (d.charts law)
  rintro u ⟨e,v⟩ ⟨_,q⟩
  rw [p.layout,p.root] at q
  have hi := d.high;rw [p.layout] at hi
  exact e.raise q (nestedTree _ _) hi (freshTree (v.higher (p.low.le u)))

theorem liftOrder {t : Rank} (p : Change h P s b) (q : Change h Q s t)
    (m : Q.E.m = P.E.m) (e : P.T h P.r = Q.T h Q.r) :
    orderSite (P.lift h s b) (Q.lift h s t) ↔ orderSite P Q := by
  obtain ⟨u,⟨⟨f,_⟩,g,_⟩,d,c⟩ := ((p.geo.both q.geo).both
    ((reading (value (Q.lift h s t)) (value (P.lift h s b))).both
      (reading (value Q) (value P)))).get
  have sign : side.lt (value (Q.lift h s t)) (value (P.lift h s b)) ↔
      side.lt (value Q) (value P) := by
    rw [← d.1,← c.1,paintValue,paintValue,paintValue,paintValue]
    simp only [Site.lift,paintAdvance]
    exact bodyEmbedding (g.bound.higher (q.fresh.low u)) (f.bound.higher (p.fresh.low u))
      g.origin f.origin g.pad (by rw [m];exact f.pad) q.high m.symm (by simp [paint,e])
  unfold orderSite
  have iff := (side.rev).trans (sign.trans (side.rev).symm)
  exact ⟨fun h => Classical.byContradiction fun n => iff.mpr n h,
    fun h => Classical.byContradiction fun n => iff.mp n h⟩

#print axioms Change.raise
#print axioms Change.result
#print axioms liftOrder
end IHMS2.Real
