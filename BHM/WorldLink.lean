import BHM.IntervalShape

namespace IHMS2.Real
open Supply Marked Copies Link Cell

variable {P Q R : Site} {x y w h i k j : Nat} {a b : Rank} {s : Stamp} {u : Window}

def Site.atPos (P : Site) (x : Nat) : Site := { P with r := x }

noncomputable def Site.bare (P : Site) (i : Nat) : Site :=
  { P with T := clear P.T (spot P.r i) }

noncomputable def Site.lift (P : Site) (h : Nat) (s : Stamp) (b : Rank) : Site :=
  { P with T := advance P.T h P.r s, a := b }

noncomputable def Site.ctx (P : Site) (u : Window) :=
  env P.E (paint P.T u) (floor u P.a)

def Site.on (P : Site) (h x : Nat) :=
  (∀ j, j < h → 0 < cols P.T j P.r) ∧ P.r ∈ path (cols P.T) h x ∧ x < P.E.n

def Site.exit (P : Site) (h x : Nat) :=
  P.r < x ∧ x < P.E.n ∧ gate (cols P.T) h P.r x

theorem paintOn (P : Site) (u h x) : support P.E (paint P.T u) h P.r x ↔ P.on h x := by
  simp only [support,regular,keyPaint,Site.on]

theorem ctxOn (P : Site) (u h x) : On (P.ctx u).tree P.r h x ↔ P.on h x :=
  onTree.trans (paintOn P u h x)

theorem ctxBare (P : Site) (u h) : (P.bare h).ctx u = remove (P.ctx u) P.r h := by
  have eq : tree P.E (unveil (paint P.T u) (spot P.r h)) =
      untag (tree P.E (paint P.T u)) (spot P.r h) := by
    funext m; simp only [tree,untag,unveilJoin]
  simp only [Site.bare,Site.ctx,paintClear,env,remove,eq]

theorem ctxLift (P : Site) (u h s b) :
    (P.lift h s b).ctx u =
      env P.E (move (paint P.T u) h P.r (pos u s)) (floor u b) := by
  simp only [Site.lift,Site.ctx,paintAdvance]

@[simp] theorem ctxAt (P : Site) (x u) : (P.atPos x).ctx u = P.ctx u := rfl

theorem ctxBareAt (P : Site) (x u h) :
    ((P.atPos x).bare h).ctx u = remove (P.ctx u) x h := ctxBare _ _ _

theorem Site.on.down (p : P.on h x) (q : (P.atPos x).on h y) : P.on h y :=
  ⟨p.1,transit p.2.1 q.2.1,q.2.2⟩

theorem Site.on.lower (p : P.on h x) (l : k ≤ h) : P.on k x :=
  ⟨fun j d => p.1 j (by omega),priorRows p.2.1 l,p.2.2⟩

theorem Site.on.next (p : P.on h x) : (P.atPos x).on h x :=
  (paintOn _ [] _ _).mp ((paintOn P [] h x).mpr p).next

theorem Site.on.self (p : P.on h x) : P.on h P.r :=
  (paintOn _ [] _ _).mp ((paintOn P [] h x).mpr p).self

theorem Site.exit.on (p : P.exit h w) (g : P.on h P.r) : P.on h w :=
  ⟨g.1,p.2.2.1,p.2.1⟩

/-- One physical relation holds on every sufficiently inclusive
finite set of stamp names, with its one fixed rank cutoff. -/
structure Project (h : Nat) (a : Rank) (P Q : Site) : Prop where
  layout : Q.E = P.E
  root : Q.r = P.r
  localFits : Ev fun u => Fits P.E.m h (floor u a) (P.ctx u) (Q.ctx u) P.r

namespace Project

theorem active (p : Project h a P Q) : P.on h P.r := by
  obtain ⟨u,d⟩ := p.localFits.get
  exact (ctxOn P u h P.r).mp d.2.2.2.root

theorem low (p : Project h a P Q) : pre P.a a := by
  rcases pre.split P.a a with q|q
  · exact q
  obtain ⟨u,d,e⟩ := (p.localFits.both (enlarge q)).get
  exact False.elim (Nat.not_lt_of_le d.1 e)

theorem high (p : Project h a P Q) : pre a Q.a := by
  rcases pre.split a Q.a with q|q
  · exact q
  obtain ⟨u,d,e⟩ := (p.localFits.both (enlarge q)).get
  exact False.elim (Nat.not_lt_of_le d.2.1 e)

theorem same (p : Project h a P Q) (l : h ≤ P.E.m) (x) : P.on h x ↔ Q.on h x := by
  obtain ⟨u,d⟩ := p.localFits.get
  rw [← ctxOn P u,← ctxOn Q u,p.root,d.2.2.2.onEq l]

theorem sameAt (p : Project h a P Q) (l : h ≤ P.E.m) (m : P.on h x) (y) :
    (P.atPos x).on h y ↔ (Q.atPos x).on h y := by
  obtain ⟨u,d⟩ := p.localFits.get
  have t := d.2.2.2.sub l ((ctxOn _ _ _ _).mpr m)
  exact (ctxOn (P.atPos x) u h y).symm.trans
    ((iff_of_eq (congrFun t y)).trans (ctxOn (Q.atPos x) u h y))

theorem highField (p : Project h a P Q) (m : P.on h x) (l : h ≤ j) :
    P.T j x = Q.T j x := by
  obtain ⟨u,d,r⟩ := (p.localFits.both (renderEq (P.T j x) (Q.T j x))).get
  apply r.mp
  have e := (d.2.2.2.coords empty (noneAllowed _ _) _ ((ctxOn _ _ _ _).mpr m)).2 j l
  simpa only [Site.ctx,env,tree,zeroMask,view,paint] using e

theorem comp (p : Project h a P Q) (q : Project h b (Q.atPos x) R)
    (l : h ≤ P.E.m) (m : P.on h x) : Project h a (P.atPos x) R := by
  refine ⟨q.layout.trans p.layout,q.root,?_⟩
  apply p.localFits.combine q.localFits
  intro u d e
  change Fits Q.E.m h _ (Q.ctx u) _ x at e
  rw [p.layout] at e
  exact d.comp e (nestedTree _ _) l ((ctxOn _ _ _ _).mpr m)

theorem unmask (p : Project h a P Q) (m : P.on h x) :
    Project h a ({P with T := clear P.T (spot x h)})
      ({Q with T := clear Q.T (spot x h)}) := by
  refine ⟨p.layout,p.root,?_⟩
  apply p.localFits.mono;intro u d
  have c := d.removeBoth ((ctxOn _ _ _ _).mpr m) (nestedTree _ _)
  rw [← ctxBareAt P x,← ctxBareAt Q x] at c
  exact c

theorem paid (p : Project h a P Q) (l : h ≤ P.E.m) (m : P.on h x)
    (q : Project h b ((Q.atPos x).bare h) R) :
    Project h a ((P.atPos x).bare h) R := by
  have k : ({P with T := clear P.T (spot x h)} : Site).on h x := by
    have z := (paintOn P [] h x).mpr m
    rw [← paintOn _ []];simp only [paintClear]
    rw [fixedSupport (i:=h) (mask:=spot x h) (by rintro _ _ ⟨_,rfl⟩;omega)]
    exact z
  exact (p.unmask m).comp (x:=x) q l k

theorem noteEq (p : Project h a P Q) (l : h ≤ P.E.m) (m : P.on h x) :
    truncate P.E.m h a (note Q.E Q.T h x) = note P.E P.T h x := by
  apply Subtype.ext
  obtain ⟨u,⟨d,e⟩,f,g,k⟩ :=
    ((p.localFits.both (reading (cut P.E.m h a (note Q.E Q.T h x).val)
      (note P.E P.T h x).val)).both ((mapCut P.E.m h a (note Q.E Q.T h x).val).both
      ((paintNote P.E P.T h x).both (paintNote Q.E Q.T h x)))).get
  apply e.2.mp
  rw [f,g,k]
  have on := (ctxOn _ u _ _).mpr m
  have r := (d.2.2.2.tests empty (noneAllowed _ _) x on h (Nat.le_refl _) l).restore
    ((ctxOn (P.atPos x) u h x).mpr m.next)
  simpa only [Site.ctx,env,tree,zeroMask] using r

theorem compare (p : Project h a P Q) (l : h ≤ P.E.m) (m : P.on h x)
    (n : (P.atPos x).on h y) :
    (side.lt (cone P.E P.T h x) (cone P.E P.T h y) ↔
      side.lt (cone Q.E Q.T h x) (cone Q.E Q.T h y)) ∧
    (side.lt (cone P.E P.T h y) (cone P.E P.T h x) ↔
      side.lt (cone Q.E Q.T h y) (cone Q.E Q.T h x)) := by
  let test (B : Site) (u : Window) :=
    Field.Lex (read u (cone B.E B.T h x)) (read u (cone B.E B.T h y)) ↔
      side.lt (cone B.E B.T h x) (cone B.E B.T h y)
  have both (B : Site) : Ev fun u => test B u ∧
      (Field.Lex (read u (cone B.E B.T h y)) (read u (cone B.E B.T h x)) ↔
      side.lt (cone B.E B.T h y) (cone B.E B.T h x)) :=
    (reading _ _).combine (reading _ _) fun _ e f => ⟨e.1,f.1⟩
  obtain ⟨u,d,⟨e,f⟩,g,k⟩ := (p.localFits.both ((both P).both (both Q))).get
  unfold test at e g
  rw [← e,← f,← g,← k,paintCone,paintCone,paintCone,paintCone]
  have r := (d.2.2.2.tests empty (noneAllowed _ _) x ((ctxOn _ _ _ _).mpr m)
    h (Nat.le_refl _) l).sign y ((ctxOn (P.atPos x) _ _ _).mpr n)
  simpa only [Site.ctx,env,tree,zeroMask,Same] using r

#print axioms highField
#print axioms comp
#print axioms unmask
#print axioms paid
#print axioms noteEq
#print axioms compare
end Project
end IHMS2.Real
