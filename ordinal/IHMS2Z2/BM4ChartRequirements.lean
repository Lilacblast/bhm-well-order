import IHMS2Z2.BM4ChartProjections

namespace IHMS2.Internal.Chart

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4
open DiagramFormula (N S NT ST)
open Z2BM4.DiagramColumns (Num Real member column below pair zero succ)
open Z2BM4.DiagramPairing (below_trans below_irrefl below_trichotomy)
variable {M : Structure.{0,0,0,0} sig} {B F G : SortContext sig} {s t : sig.SortSymbol}

open OrdinalChart (Code IsWellOrder InitialIso Below)
open OrdinalTypes (Label OrdType typeOf)
variable {hM : Theory.Models M Z2}

variable {a b c d e f x y z u v w : OrdType hM}

open OP
variable {P : OrdType hM → Prop}
variable {A B' : (OrdType hM → Prop) → Prop}

/-- A finite collection of requirements met by closing under the displayed
    family of partial binary operations. The hull always starts with all
    natural ordinals of the model, including nonstandard ones. -/
def Can (A : (OrdType hM → Prop) → Prop) :=
  ∃ J : Num M → OrdType hM → OrdType hM → OrdType hM → Prop,
    PredNOOO J ∧ (∀ {n x y u v}, J n x y u → J n x y v → u = v) ∧
    ∀ P, (∀ n, P (natO hM n)) →
      (∀ {n x y z}, P x → P y → J n x y z → P z) → A P

theorem Can.weaken (a : Can A) (f : ∀ P, A P → B' P) : Can B' := by
  obtain ⟨j,t,u,h⟩ := a
  exact ⟨j,t,u,fun p n k => f p (h p n k)⟩

theorem Can.and (a : Can A) (b : Can B') : Can (fun P => A P ∧ B' P) := by
  obtain ⟨j,t,u,h⟩ := a
  obtain ⟨k,d,v,g⟩ := b
  let J := fun n x y z =>
    (∃ i, n = pair (zero M) i ∧ j i x y z) ∨
    (∃ i, n = pair (succ (zero M)) i ∧ k i x y z)
  refine ⟨J,?_,?_,?_⟩
  · intro B n x y z m s t' w
    unfold J
    repeat' first | apply t | apply d | chart_rule
  · rintro _ _ _ _ _ (⟨i,rfl,e⟩|⟨i,rfl,e⟩) (⟨l,f,r⟩|⟨l,f,r⟩)
    · obtain rfl := (DiagramPairing.injective hM f).2
      exact u e r
    · exact ((hM _ .nonzero) _ (DiagramPairing.injective hM f).1.symm).elim
    · exact ((hM _ .nonzero) _ (DiagramPairing.injective hM f).1).elim
    · obtain rfl := (DiagramPairing.injective hM f).2
      exact v e r
  · intro P n c
    exact ⟨h P n fun {_ _ _ _} x y z => c x y (.inl ⟨_,rfl,z⟩),
           g P n fun {_ _ _ _} x y z => c x y (.inr ⟨_,rfl,z⟩)⟩

def Witness (p : OrdType hM → OrdType hM → OrdType hM → Prop)
    (P : OrdType hM → Prop) :=
  ∀ {x y}, P x → P y → (∃ z, p x y z) → ∃ z, P z ∧ p x y z

theorem PredOOO.skolem {p : OrdType hM → OrdType hM → OrdType hM → Prop}
    (d : PredOOO p) : Can (Witness p) := by
  let j := fun (_ : Num M) x y z => p x y z ∧ ∀ t, ol t z → ¬p x y t
  refine ⟨j,?_,?_,?_⟩
  · intro B n x y z u v w t
    unfold j
    repeat' first | apply d | chart_rule
  · intro n x y u v a b
    exact ol.eq (fun l => b.2 _ l a.1) (fun l => a.2 _ l b.1)
  · intro P _ g x y a b e
    have k : PredO (p x y) := fun z => d (O.const _) (O.const _) z
    obtain ⟨t,m⟩ := k.min e
    exact ⟨t,g (n := zero M) a b m,m.1⟩

theorem Can.const (a : OrdType hM) : Can (fun P => P a) := by
  have d : PredOOO (fun (_ _ z : OrdType hM) => z = a) := fun _ _ t => t.eq (O.const _)
  obtain ⟨j,t,u,h⟩ := d.skolem
  refine ⟨j,t,u,fun P n k => ?_⟩
  obtain ⟨_,p,rfl⟩ := h P n k (n (zero M)) (n (zero M)) ⟨_,rfl⟩
  exact p

theorem Can.paired (hM : Theory.Models M Z2) : Can (@Collapse.Paired _ hM) := by
  have p : PredOOO (fun x y z : OrdType hM => pack x y = z) :=
    fun a b c => (link_def a b c).congr fun _ => link_iff
  have l : PredOOO (fun x _ z : OrdType hM => fst x = z) :=
    fun a _ c => R.fst a.graph Shift.start c
  have r : PredOOO (fun x _ z : OrdType hM => snd x = z) :=
    fun a _ c => R.snd a.graph Shift.start c
  apply (p.skolem.and (l.skolem.and r.skolem)).weaken
  rintro P ⟨k,m,n⟩ x y
  constructor
  · intro h
    obtain ⟨_,a,t⟩ := m h h ⟨_,rfl⟩
    obtain ⟨_,b,w⟩ := n h h ⟨_,rfl⟩
    rw [←t,first] at a
    rw [←w,second] at b
    exact ⟨a,b⟩
  · rintro ⟨a,b⟩
    obtain ⟨_,p,rfl⟩ := k a b ⟨_,rfl⟩
    exact p

structure MapHull (P : OrdType hM → Prop) (q : OrdType hM)
    (C : OrdType hM → OrdType hM → Prop) : Prop extends Collapse P q C where
  paired : Collapse.Paired P
  numbers : ∀ i, P (natO hM i)

theorem Can.obtainHull (a : Can A) : ∃ P q C, MapHull P q C ∧ A P := by
  obtain ⟨j,d,e,h⟩ := a.and (Can.paired hM)
  let L := fun n x => natO hM n = x
  have s : Hull.System L j :=
    ⟨fun u v => (O.nat u).eq v,d,fun r t => r.symm.trans t,e⟩
  obtain ⟨_,r,q,C,b⟩ := s.hull
  have n : ∀ i, Hull.Range L j (natO hM i) := fun i => r.starts (i := i) rfl
  obtain ⟨a,p⟩ := h _ n (fun u v w => r.apply u v w)
  exact ⟨_,q,C,⟨b,p,n⟩,a⟩

#print axioms Can.obtainHull

end IHMS2.Internal.Chart
