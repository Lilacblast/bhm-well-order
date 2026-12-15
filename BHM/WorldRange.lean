import BHM.ObservationSites

namespace IHMS2.Real
open Supply Marked Copies Link Cell

variable {P Q R : Site} {T : Canvas} {x y z w h i k j : Nat} {a b : Rank}

theorem Twin.paintAll (p : Twin T h x y) (u : Window) : Return (paint T u) h x y := by
  exact ⟨by rw [keyPaint];exact p.1⟩

theorem readTwin (T h x y) : Ev fun u => Return (paint T u) h x y ↔ Twin T h x y := by
  apply Ev.of;intro u
  exact ⟨fun e => ⟨by rw [← keyPaint T u];exact e.1⟩,fun e => e.paintAll u⟩

theorem wholeSign (E T h x y) : Ev fun u =>
    coneLess E (paint T u) h x y ↔ side.lt (cone E T h x) (cone E T h y) := by
  apply (reading _ _).mono
  intro u g
  rw [← g.1,paintCone,paintCone];exact Iff.rfl

/-- Only the part of the path at or above the base height is needed
for the same-label observation argument. -/
def Band (h : Nat) (P : Site) (v : Nat) :=
  P.on h v ∧ ∀ z ∈ path (cols P.T) h v, P.r ≤ z → cols P.T h P.r ≤ cols P.T h z

def Laws (h : Nat) (P : Site) := Ev fun u => Law P.E (paint P.T u) h (Band h P)

theorem Point.band (p : Point h P x) : Band h P x := ⟨p.2.1,p.2.2.1.2.2⟩

theorem Band.root (q : P.on h P.r) : Band h P P.r := by
  refine ⟨q,?_⟩
  intro y m l;rw [Nat.le_antisymm (pathLimit m) l];exact Nat.le_refl _

theorem Band.closed (h P) : Closed (cols P.T) h (Band h P) := by
  intro x y v a b c
  have l := Nat.le_trans (pathLimit a.1.2.1) c.2
  exact ⟨b.1.between c.1 l,fun _ m g => b.2 _ (transit m c.1) g⟩

theorem Laws.range (law : Laws h P) (p : Entry h P x) (q : Point h P y)
    (d : x ∈ prev h P y)
    (low : ∀ v ∈ prev h P y, side.le (cone P.E P.T h P.r) (cone P.E P.T h v)) :
    side.lt (cone P.E P.T h y) (cone P.E P.T h x) := by
  have uniform := Ev.finite (List.range P.E.n) (fun v u =>
    (Return (paint P.T u) h P.r v ↔ Twin P.T h P.r v) ∧
    (coneLess P.E (paint P.T u) h v P.r ↔ side.lt (cone P.E P.T h v) (cone P.E P.T h P.r)))
    (fun v _ => (readTwin ..).both (wholeSign ..))
  obtain ⟨u,⟨f,e⟩,s⟩ := ((law.both uniform).both (wholeSign P.E P.T h y x)).get
  have t := inPrev.mp d
  have first : NextAt (paint P.T u) h P.r x := by
    refine ⟨p.1.2.2.paintAll u,p.1.1,?_⟩
    intro v m l g c
    rw [keyPaint] at m
    have a := p.1.2.1.between m.1 m.2
    have b := (e v (List.mem_range.mpr a.2.2)).1.mp c
    have k : v ∈ prev h P x := inPrev.mpr ⟨⟨l,a,b⟩,g,m.1⟩
    rw [p.2] at k;contradiction
  apply s.mp
  apply f.range (Band.root q.2.1.self) p.1.band q.band first
    ((p.1.2.2.part q.2.2 t.2.2).paintAll u) t.2.1
  intro z m l c
  rw [keyPaint] at m
  have r := Nat.lt_of_lt_of_le p.1.1 m.2
  have a := q.2.1.between m.1 (Nat.le_of_lt r)
  have b := e z (List.mem_range.mpr a.2.2)
  have k : z ∈ prev h P y := inPrev.mpr ⟨⟨r,a,b.1.mp c⟩,l,m.1⟩
  exact fun v => side.rev.mpr (b.2.mp v) (low _ k)

#print axioms Laws.range

theorem Project.band (d : Project h a P Q) (l : h ≤ P.E.m) : Band h P = Band h Q := by
  funext y;apply propext
  constructor
  · intro p
    refine ⟨(d.same l _).mp p.1,?_⟩
    rw [d.root]
    intro z m t
    have g := (d.chain l p.1 t).mpr m
    rw [← d.key d.active,← d.key (p.1.between g t)]
    exact p.2 _ g t
  intro q
  have p := (d.same l _).mpr q.1
  refine ⟨p,?_⟩
  intro z m t
  rw [d.key d.active,d.key (p.between m t),← d.root]
  exact q.2 _ ((d.chain l p t).mp m) (by rw [d.root];exact t)

theorem Project.laws (d : Project h a P Q) (l : h ≤ P.E.m) (law : Laws h P) :
    Laws h Q := by
  apply law.combine d.chart
  intro u r p
  rw [d.layout,← d.band l]
  have c := relCarry p.2.2.2 l
  have sub (x) (k : Band h P x) := (paintOn P u h x).mpr k.1
  obtain ⟨z,off⟩ := c.height
  have small : Carry P.E (paint P.T u) (paint Q.T u) h (Band h P) :=
    ⟨by rw [keyPaint];exact Band.closed ..,
      fun _ _ a b => c.segmentEq (sub _ a) (sub _ b),
      ⟨z,fun x m => off _ (sub x m)⟩,
      fun _ _ a b => c.tails (sub _ a) (sub _ b),
      fun _ _ a b => c.signs (sub _ a) (sub _ b)⟩
  exact small.transmit r

theorem Site.on.bandAfter (d : P.on (h+1) x) (l : P.r < x)
    (q : Band h (P.atPos x) y) : P.on (h+1) y := by
  have p := d.lower (Nat.le_succ h)
  have g : x ∈ path (cols P.T) h y := q.1.2.1
  refine ⟨d.1,keepRoot (transit p.2.1 g) ?_,q.1.2.2⟩
  intro v m t
  rcases Nat.le_total v x with b|b
  · exact insideRank d.2.1 (comparable m g b) t
  exact Nat.lt_of_lt_of_le (insideRank d.2.1 (memLast _ _ _) l) (q.2 _ m b)

theorem Prepared.lawsAt (d : Prepared h P) (p : P.on (h+1) x) (l : P.r < x) :
    Laws h (P.atPos x) :=
  d.law.mono fun u e => e.small fun _ m => (paintOn P u _ _).mpr (p.bandAfter l m)

def OpenLaw (h : Nat) (P : Site) :=
  Ev fun u => Law P.E (paint P.T u) h (P.on h)

theorem OpenLaw.band (f : OpenLaw h P) : Laws h P :=
  f.mono fun _ d => d.small fun _ m => m.1

theorem OpenLaw.step (f : OpenLaw h P) : Ready h P :=
  f.mono fun u d => d.small fun _ m => (paintOn P u h _).mp (m.lower (Nat.le_succ _))

theorem sourceOpen {E : Layout} {M : Rows} {r : Nat}
    (data : BSource M E.n E.len) (pad : blank (encode M) E.m)
    (pos : 0 < h) (hi : h ≤ E.m) (v : Project h a (source E M b r) Q) :
    OpenLaw h Q := by
  apply v.chart.mono
  intro u k
  have q := sourceProjection data pad pos hi (T:=paint Q.T u) (r:=r) k.2.2.2
  have m := funext (fun x => propext (paintOn Q u h x))
  rw [← m,v.layout,v.root];exact q

#print axioms Project.laws
#print axioms Prepared.lawsAt
#print axioms sourceOpen
end IHMS2.Real
