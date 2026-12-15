import BHM.WorldMove

namespace IHMS2.Real
open Supply Marked Copies Link Cell

variable {P Q R : Site} {x y w h i k j : Nat} {a b : Rank} {s : Stamp} {u : Window}

structure Prepared (h : Nat) (P : Site) : Prop where
  high : h < P.E.m
  active : P.on (h+1) P.r
  stock : Bounded P
  law : Ready h P
  spent : Paid h (Level h) P

theorem Level.prepare (p : Level (h+1) P) (l : 0 < h) : Prepared h P :=
  ⟨p.geo.first.2.1,p.geo.first.2.2,p.geo.bounded,
    p.geo.mono (fun _ g => g.1.laws h l (Nat.lt_succ_self _)),p.paid l (Nat.lt_succ_self _)⟩

theorem Prepared.atPos (p : Prepared h P) (m : P.on (h+1) x) :
    Prepared h (P.atPos x) := by
  refine ⟨p.high,m.next,p.stock,?_,?_⟩
  · apply p.law.mono
    intro u d
    exact d.small (fun y q => ((paintOn _ u _ _).mpr m).down q)
  intro w s n e d Q q
  have g : P.exit h w := ⟨Nat.lt_of_le_of_lt (pathLimit m.2.1) e.1,e.2.1,
    gateOfGate m.2.1 e.2.2 e.1⟩
  exact p.spent g d Q q

theorem Project.chart (v : Project h a P Q) :
    Ev fun u => Fits P.E.m h (floor u a)
      (env P.E (paint P.T u) (floor u P.a))
      (env P.E (paint Q.T u) (floor u Q.a)) P.r := by
  apply v.localFits.mono
  intro u e;unfold Site.ctx at e;rw [v.layout] at e;exact e

theorem Project.exit (v : Project h a P Q) (hi : h ≤ P.E.m)
    (m : Q.exit h w) : P.exit h w := by
  obtain ⟨u,e⟩ := v.chart.get
  have b := m.2.1;rw [v.layout] at b
  have l := m.1;rw [v.root] at l
  have g := m.asGate u;rw [v.root] at g
  have q := (gateRel e.2.2.2 hi b).mp g
  rw [keyPaint] at q;exact ⟨l,b,q⟩

theorem Prepared.pass (p : Prepared h P) (v : Project h a P Q) (q : Geometry h Q) :
    Prepared h Q := by
  have hi := p.high
  refine ⟨v.layout.symm ▸ hi,?_,q.bounded,?_,?_⟩
  · obtain ⟨u,e⟩ := v.chart.get
    have g := inheritRegular e hi ((paintOn P u _ _).mpr p.active)
    rw [Site.on,v.layout,v.root]
    unfold regular at g;rw [keyPaint] at g
    exact ⟨g,memLast _ _ _,p.active.2.2⟩
  · apply p.law.combine v.chart
    intro u d e;rw [v.layout,v.root]
    exact inheritLaw e hi ((paintOn P u _ _).mpr p.active) d
  rintro w c n ex o R ⟨z,b,t⟩
  have d := v.exit (Nat.le_of_lt hi) ex
  have m := d.on v.active
  exact p.spent d ((v.highField m (Nat.le_refl _)).trans o) R
    ⟨z,a,v.paid (Nat.le_of_lt hi) m t⟩

theorem Prepared.raise (p : Prepared h P) (v : Project h a P Q) (q : Level h Q)
    (hi : pre Q.a s.1) (next : before s.1 b) (due : Payment h Q s) :
    Level (h+1) (Q.lift h s b) ∧ Project (h+1) a P (Q.lift h s b) := by
  have t := p.pass v q.geo
  have d : Change h Q s b := ⟨q.geo,t.high,t.active,hi,next⟩
  exact ⟨d.result q t.law t.spent due,d.raise t.law v p.stock⟩

theorem Prepared.single (p : Prepared h P) (v : Project h a P Q) (q : Level h Q) :
    ∃ R, Level (h+1) R ∧ Project (h+1) a P R := by
  obtain ⟨s,l,d⟩ := Real.single q.geo
  obtain ⟨b,t⟩ := after s.1
  exact ⟨_,p.raise v q (.inr l) t d⟩

#print axioms Prepared.single

theorem bottomStamp (a : Rank) : ∃ s : Stamp, ∀ u, pos u s = floor u a := by
  obtain ⟨z,_,g⟩ := least (fun _ => True) ⟨fun _ => 0,trivial⟩
  refine ⟨(a,z),?_⟩
  intro u
  unfold pos floor
  apply congrArg (fun p => count p u)
  funext x;apply propext
  exact ⟨fun d => d.elim id (fun v => False.elim (g x.2 v.2 trivial)),Or.inl⟩

def Start (P : Site) := Ev fun u =>
  let T := paint P.T u
  plain T ∧ stocked T (floor u P.a) ∧ blank T P.E.m ∧ 0 < P.E.m ∧
    support P.E T 1 P.r P.r ∧ Siblings P.E T P.r ∧ Shape P.E T P.r

theorem Start.oneLift (g : Start P) (l : pre P.a a)
    (k : ∀ u, pos u s = floor u a) (d : Supply.before a b) :
    Level 1 (P.lift 0 s b) ∧ Project 1 a P (P.lift 0 s b) := by
  let Q := P.lift 0 s b
  have up : Ev fun u =>
      (Stage geometryOnly Q.E (paint Q.T u) (floor u Q.a) 1 Q.r ∧
        Shape Q.E (paint Q.T u) Q.r) ∧ Fits P.E.m 1 (floor u a) (P.ctx u) (Q.ctx u) P.r := by
    apply g.combine (enlarge d)
    rintro u ⟨f,o,p,t,r,z,e⟩ hi
    have stock := o.higher (l.le u)
    have y := startRel r f stock p
    have names := stamp (r:=P.r) (h:=0) f stock
    have j : Stage geometryOnly P.E (move (paint P.T u) 0 P.r (floor u a)) (floor u b) 1 P.r :=
      ⟨names.1,names.2.higher hi,p.moveBlank t,r.2.2,by omega,t,y.1,
       startSiblings f stock p t r.1 z,fun _ _ _ => False.elim (by omega),
       fun _ _ _ => False.elim (by omega)⟩
    simp only [Q,Site.lift,Site.ctx,paintAdvance,k]
    exact ⟨⟨j,e.moveShape r.1⟩,l.le u,Nat.le_of_lt hi,fun _ _ => rfl,y.2⟩
  exact ⟨levelRule.mpr ⟨up.mono (fun _ v => v.1),fun _ _ _ => False.elim (by omega)⟩,
    rfl,rfl,up.mono (fun _ v => v.2)⟩

theorem Start.one (g : Start P) (l : pre P.a a) :
    ∃ Q, Level 1 Q ∧ Project 1 a P Q := by
  obtain ⟨s,k⟩ := bottomStamp a
  obtain ⟨b,d⟩ := after a
  exact ⟨_,g.oneLift l k d⟩

#print axioms Start.oneLift

theorem Level.start (g : Level h P) (u : P.on 1 w) : Start (P.atPos w) := by
  apply g.geo.mono
  intro z d
  have p := (paintOn P z 1 w).mpr u
  exact ⟨d.1.origin,d.1.bound,d.1.pad,Nat.lt_of_lt_of_le d.1.low d.1.high,p.next,
    d.1.subSorted p,d.2.sub p⟩

theorem projectAt (g : Level h P) (m : P.on h x) (l : pre P.a a) :
    ∃ Q, Level h Q ∧ Project h a (P.atPos x) Q := by
  induction h with
  | zero => exact False.elim (Nat.lt_irrefl _ g.geo.first.1)
  | succ h ih =>
    rcases Nat.eq_zero_or_pos h with e|e
    · subst h;exact (g.start m).one l
    obtain ⟨Q,t,p⟩ := ih (g.small e (Nat.le_succ h)) (m.lower (Nat.le_succ h))
    exact ((g.prepare e).atPos m).single p t

variable {M : Rows} {E : Layout} {r : Nat}

noncomputable def source (E : Layout) (M : Rows) (a : Rank) (r : Nat) : Site :=
  ⟨E,original M,a,r⟩

theorem sourceOn (M : Rows) (a) (l : r < E.n) (h) : (source E M a r).on h r :=
  (paintOn _ [] _ _).mp (supportedAt _ l)

theorem prepareSource (data : BSource M E.n E.len) (pad : blank (encode M) E.m)
    (pos : 0 < h) (hi : h < E.m) (l : r < E.n) (a) :
    Prepared h (source E M a r) := by
  refine ⟨hi,sourceOn M a l _,Ev.of (fun _ _ _ => trivial),?_,?_⟩
  · exact Ev.of fun _ => (sourceLaw data pad pos (Nat.le_of_lt hi)).small fun _ g => g.2.2
  intro _ _ _ _ t;contradiction

theorem sourceProject (data : BSource M E.n E.len) (pad : blank (encode M) E.m)
    (pos : 0 < h) (hi : h ≤ E.m) (l : r < E.n) (le : pre a b) :
    ∃ Q, Level h Q ∧ Project h b (source E M a r) Q := by
  induction h with
  | zero => contradiction
  | succ h ih =>
    rcases Nat.eq_zero_or_pos h with e|e
    · subst h
      apply Start.one _ le
      apply Ev.of
      intro u
      refine ⟨fun _ _ => trivial,fun _ _ => trivial,pad,hi,supportedAt _ l,?_,shapeSource data _⟩
      intro x y _ f d q
      exact rawSiblings data pad hi d f.2.2 q
    obtain ⟨Q,t,p⟩ := ih e (Nat.le_of_lt hi)
    exact (prepareSource data pad e hi l a).single p t

#print axioms projectAt
#print axioms sourceProject
end IHMS2.Real
