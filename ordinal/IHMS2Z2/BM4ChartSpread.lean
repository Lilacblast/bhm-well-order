import IHMS2Z2.BM4ChartGapRows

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

open OP Machine
variable {X : Real M}

namespace Inner

variable {i j k : OrdType hM → OrdType hM} {f g : OrdType hM → Num M}
variable {p r : OrdType hM → Prop}

variable {U V W : OrdType hM → SetOf hM X}

variable {R S T : SetOf hM X}

variable {L : Num M → SetOf hM X → SetOf hM X → Prop}
variable {i' j' n m : Num M}
open DiagramColumns (below_succ below_zero)

variable {A B : Obj hM X}

theorem Inc.inject (a : Inc A) (e : get A n = get A m) : n = m := by
  rcases below_trichotomy hM n m with t|t|t
  · have l := a _ _ t
    rw [e] at l
    exact (below_irrefl hM _ l).elim
  · exact t
  · have l := a _ _ t
    rw [e] at l
    exact (below_irrefl hM _ l).elim

theorem Inc.reflect (a : Inc A) (e : below (get A n) (get A m)) : below n m := by
  rcases below_trichotomy hM n m with t|rfl|t
  · exact t
  · exact (below_irrefl hM _ e).elim
  · exact (below_irrefl hM _ (below_trans hM e (a _ _ t))).elim

namespace Gap
variable (D : Gap hM X) {P : Pool hM X}

structure Spread (A B R : Obj hM X) : Prop where
  eqn : ∀ i, row R (get A i) = row B i
  loc : ∀ j, row R j ≠ D.vacant → ∃ i, get A i = j

def Place (A B : Obj hM X) (j : Num M) (x : Obj hM X) :=
  (∀ i, get A i = j → x = row B i) ∧ (x ≠ D.vacant → ∃ i, get A i = j)

theorem spread (a : Inc A) (B : Obj hM X) : ∃ R, D.Spread A B R := by
  have d : Invariant (D.Place A B) := by
    intro _ _ _ _
    unfold Place Ne
    code_solve
  obtain ⟨R,r⟩ := chooseAll (P := D.Place A B) d (by
    intro j
    by_cases h : ∃ i, get A i = j
    · obtain ⟨i,rfl⟩ := h
      exact ⟨row B i,fun k e => by rw [a.inject e],fun _ => ⟨_,rfl⟩⟩
    exact ⟨D.vacant,fun i e => (h ⟨i,e⟩).elim,fun t => (t rfl).elim⟩)
  exact ⟨R,fun i => (r _).1 _ rfl,fun j => (r j).2⟩

theorem sparseSolved (a : Inc A) (B : Obj hM X)
    (src : ∀ i, D.Elig P (get A i) (D.val (row B i)))
    (bad : ∀ i j, below i j → ¬D.E (D.val (row B i)) (D.val (row B j)))
    (safe : D.Safe B)
    (bound : ∀ R, D.Spread A B R → ∀ i x,
      D.Elig (D.Meet P R) (get A i) x → D.V (D.val (row B i)) x)
    (live : D.Live B) (first : D.Open (row B (zero M))) : D.Solved P := by
  obtain ⟨R,r⟩ := D.spread a B
  refine ⟨R,get A (zero M),?_,?_,?_,?_,?_,?_,?_⟩
  · intro i p
    obtain ⟨k,rfl⟩ := r.loc _ p
    rw [r.eqn]
    exact src k
  · intro i j l p q
    obtain ⟨k,rfl⟩ := r.loc _ p
    obtain ⟨m,rfl⟩ := r.loc _ q
    rw [r.eqn,r.eqn]
    exact bad k m (a.reflect l)
  · intro i j z l p e
    obtain ⟨k,rfl⟩ := r.loc _ p
    obtain ⟨m,rfl⟩ := r.loc _ (D.present e)
    unfold Offers at e
    rw [r.eqn] at e p ⊢
    exact safe k m z (a.reflect l) p e
  · intro i x t
    obtain ⟨k,rfl⟩ := r.loc _ (D.present t.1.2)
    rw [r.eqn]
    exact bound R r k x t
  · obtain ⟨F,s,e⟩ := live
    refine ⟨F,s,fun n => ?_⟩
    obtain ⟨i,g⟩ := e n
    exact ⟨get A i,by unfold Offers;rw [r.eqn];exact g⟩
  · rw [r.eqn]
    exact first
  · intro j l
    apply Classical.byContradiction
    intro p
    obtain ⟨k,rfl⟩ := r.loc _ p
    exact below_zero hM _ (a.reflect l)

end Gap
end Inner
#print axioms Inner.Gap.sparseSolved

end IHMS2.Internal.Chart
