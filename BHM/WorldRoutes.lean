import BHM.WorldRange

namespace IHMS2.Real
open Supply Marked Copies Link Cell Route

variable {P Q R : Site} {T : Canvas} {x y z w h i k j m : Nat} {a b : Rank} {A : Group}

noncomputable def token (P : Site) : Token := ⟨short (value P),shortNormal _⟩

def ord (P Q : Site) := scale.le (token P) (token Q)
def mass (P : Site) := P.E.len P.r

theorem Geometry.tokenEq (d : Geometry h P) : (token P).val = value P := d.normal

theorem Geometry.ordEq (p : Geometry h P) (q : Geometry i Q) :
    ord P Q ↔ orderSite P Q := by
  change side.le (token P).val (token Q).val ↔ _
  rw [p.tokenEq,q.tokenEq];exact Iff.rfl

theorem anti {x y} (l : scale.le x y) (r : scale.le y x) : x = y := by
  apply Subtype.ext
  exact (show side.le x.val y.val from l).resolve_right fun t => side.rev.mpr t r

def Step (h : Nat) (P Q : Site) :=
  Level h P ∧ ∃ x, Entry h P x ∧ Draw h (P.atPos x) Q

theorem Step.less (p : Step h P Q) : mass Q < mass P := by
  obtain ⟨d,x,v,_,a,e⟩ := p
  unfold mass;rw [e.layout,e.root]
  exact lowerSize d.geo v.1.2.1 v.1.1

theorem Step.diff (p : Step h P Q) : token P ≠ token Q := by
  have l : Q.E.len Q.r < P.E.len P.r := p.less
  obtain ⟨d,_,_,q,a,e⟩ := p
  intro eq
  have w := congrArg List.length (congrArg Subtype.val eq)
  rw [d.geo.tokenEq,q.geo.tokenEq,valueSize,valueSize,e.layout] at w
  rw [e.layout] at l
  have m : 0 < P.E.m := Nat.lt_of_lt_of_le d.geo.first.1 d.geo.first.2.1
  exact Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_right l m) w.symm

noncomputable def paths (h : Nat) : Paths Site Token Nat where
  L := scale
  anti := fun _ _ => anti
  value := token
  word P := note P.E P.T h
  pts := pts h
  prev := prev h
  prior := fun _ _ _ _ e => inPts.mpr (inPrev.mp e).1
  branch := fun _ _ _ _ _ e => (priorFirst e).2
  mass := mass
  step := Step h
  decr := fun _ _ e => e.less
  ne := fun _ _ e => e.diff

theorem pathEntry : (paths h).Entry P x ↔ Entry h P x :=
  and_congr inPts Iff.rfl

theorem branch (l : Level h P) (p : Entry h P x) (q : Level h Q)
    (d : Project h a (P.atPos x) Q) :
    (paths h).Branch P Q x (truncate P.E.m h a) := by
  have hi : h ≤ (P.atPos x).E.m := l.geo.first.2.1
  refine ⟨restoration ..,pathEntry.mpr p,?_,?_,?_,?_⟩
  · have eq : note Q.E Q.T h x = token Q := by
      apply Subtype.ext;rw [← show Q.r = x from d.root,q.geo.note,q.geo.tokenEq]
    change _ = truncate P.E.m h a (token Q)
    rw [← eq]
    exact (d.noteEq hi d.active).symm
  · intro y m
    have act := (d.point hi).mpr (inPts.mp m)
    exact (d.noteEq hi act.2.1).symm
  · intro y m
    have e := (d.point hi).mpr (inPts.mp m)
    exact ⟨inPts.mpr (p.inside e),(p.split e).trans (congrArg _ (d.prior hi e.2.1))⟩
  intro y m v g
  have prior : x ∈ prev h P y := by
    change prev h P y = _ at g
    rw [g];exact List.mem_cons_self
  exact inPts.mpr ((d.point hi).mp (p.backward (inPts.mp m) prior))

theorem Geometry.raw (g : Geometry h P) : ∀ c ∈ value P, Plain c := by
  obtain ⟨u,f,_⟩ := g.get
  intro c p
  apply (plainRead u).mp;apply bodyRaw (E:=P.E) (r:=P.r) f.origin
  rw [← paintValue];exact List.mem_map.mpr ⟨_,p,rfl⟩

theorem Geometry.full (g : Geometry h P) : cone P.E P.T h P.r = value P := by
  obtain ⟨u,⟨f,_⟩,k⟩ := (g.both (reading (cone P.E P.T h P.r) (value P))).get
  apply k.2.mp
  rw [paintCone,paintValue,f.positive.full (Nat.lt_of_lt_of_le f.low f.high)]

theorem reverseLt {x y s t} (q : side.lt x y ↔ side.lt s t) :
    side.le y x ↔ side.le t s := by
  have v := side.rev.trans (q.trans side.rev.symm)
  exact ⟨fun h => Classical.byContradiction fun n => v.mpr n h,
    fun h => Classical.byContradiction fun n => v.mp n h⟩

theorem signBack (l : Level h P) (q : Level h Q) (d : Project h a (P.atPos x) Q)
    (v : Point h Q y) :
    side.le (value Q) (cone Q.E Q.T h y) ↔
      side.le (cone P.E P.T h x) (cone P.E P.T h y) := by
  have hi : h ≤ (P.atPos x).E.m := l.geo.first.2.1
  have z := d.compare hi d.active (y:=y) ((d.same hi _).mpr v.2.1)
  rw [← q.geo.full,d.root]
  exact reverseLt z.2.symm

#print axioms branch
#print axioms signBack

noncomputable def sub (h : Nat) (A : Group) : Paths (Subtype A) Token Nat where
  L := scale
  anti := fun _ _ => anti
  value P := token P.val
  word P := note P.val.E P.val.T h
  pts P := pts h P.val
  prev P := prev h P.val
  prior := fun _ _ _ _ e => inPts.mpr (inPrev.mp e).1
  branch := fun _ _ _ _ _ e => (priorFirst e).2
  mass P := mass P.val
  step P Q := Step h P.val Q.val
  decr := fun _ _ e => e.less
  ne := fun _ _ e => e.diff

structure Observed (m h : Nat) (A : Group) : Prop where
  member : ∀ ⦃P⦄, A P → Level h P
  width : ∀ ⦃P⦄, A P → P.E.m = m
  law : ∀ ⦃P⦄, A P → Laws h P
  child : ∀ ⦃P Q⦄, A P → Step h P Q → A Q

namespace Observed
variable (g : Observed m h A)
include g

noncomputable def cones : (sub h A).Cones Text where
  order := side.scale
  base P := value P.val
  full P := cone P.val.E P.val.T h
  separates := by
    intro P v _ Z
    have z := (g.member Z.property).geo
    have e := separate (x:=cone P.val.E P.val.T h v) z.raw
    change (side.le (token Z.val).val (short _) ↔ side.le _ _) ∧
      (side.le (short _) (token Z.val).val ↔ side.le _ _)
    rw [z.tokenEq];exact ⟨reverseLt e.1,reverseLt e.2⟩

theorem steps : g.cones.Steps := by
  intro P Q e
  obtain ⟨p,x,v,q,a,d⟩ := e
  have k := branch p v q d
  refine ⟨x,truncate P.val.E.m h a,?_,?_⟩
  · exact ⟨k.good,k.entry,k.root,k.mapped,k.sub,k.back⟩
  intro y u
  exact signBack p q d (inPts.mp u)

theorem range : g.cones.Range := by
  intro P x y ps m e _ w _
  change prev h P.val y = x :: ps at e
  have p := priorFirst e
  have t : x ∈ prev h P.val y := by rw [e];exact List.mem_cons_self
  apply side.rev.mpr
  have f := (g.member P.property).geo.full
  apply (g.law P.property).range p (inPts.mp m) t
  intro v u;rw [f];exact w v u

theorem common : (sub h A).Common := by
  intro f
  obtain ⟨a,w⟩ := beyond (fun i => (f i).val.a)
  refine ⟨truncate m h a,restoration ..,?_⟩
  intro i x e
  have p := g.member (f i).property
  have t : Entry h (f i).val x := pathEntry.mp e
  obtain ⟨Q,q,d⟩ := projectAt p t.1.2.1 (.inr (w i))
  have s : Step h (f i).val Q := ⟨p,x,t,q,a,d⟩
  have k := branch p t q d
  rw [g.width (f i).property] at k
  exact ⟨⟨Q,g.child (f i).property s⟩,s,k.good,k.entry,k.root,k.mapped,k.sub,k.back⟩

noncomputable def size : (sub h A).Size where
  pool n t := t.val.length ≤ n * m
  root := by
    intro P n l
    change (token P.val).val.length ≤ n * m
    rw [(g.member P.property).geo.tokenEq,valueSize,g.width P.property]
    exact Nat.mul_le_mul_right _ l
  cone := by
    intro P n l v q
    have z : Point h P.val v := inPts.mp q
    have d := lowerSize (g.member P.property).geo z.2.1 z.1
    have t := noteSize P.val.E P.val.T h v
    rw [g.width P.property] at t
    exact Nat.le_trans t (Nat.mul_le_mul_right m (Nat.le_trans (Nat.le_of_lt d) l))
  well := by
    intro n f q
    exact small (n*m) (fun i => (f i).val) q

theorem facts : (paths h).obs.Facts A :=
  ⟨g.size.bounded,g.cones.links g.steps,g.cones.rangeBound g.steps g.range,
    Paths.covers g.common,fun _ _ p => g.child p⟩

#print axioms facts
end Observed
end IHMS2.Real
