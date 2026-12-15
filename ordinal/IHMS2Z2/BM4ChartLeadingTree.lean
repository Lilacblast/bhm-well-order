import IHMS2Z2.BM4ChartObligations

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

variable {A B C D F G Y Z : Obj hM X}
variable {E H : Obj hM X → Obj hM X → Prop}

/-- An input which has a predecessor must have a nonempty leading tree.
    Only such inputs are used when lifting a descent. -/
structure Leading (hM : Theory.Models M Z2) (X : Real M)
    (lt : Num M → Num M → Prop) where
  levels : Nat → Layer hM X
  last : Nat
  bottom : (levels 0).Bottom
  up : ∀ i, i < last → (levels i).Up (levels (i+1))
  down : ∀ i, i < last → (levels i).Down (levels (i+1))
  top : (levels last).Top
  root : Num M → Obj hM X → Prop
  defn : Invariant root
  existsRoot : ∀ n k, lt k n → ∃ x, root n x
  actual : ∀ n x, root n x → (levels 0).actual x
  reflect : ∀ i j x y, root i x → root j y →
    (levels 0).obs.V x y → ¬lt j i

theorem Leading.good {lt : Num M → Num M → Prop} (t : Leading hM X lt) :
    Well (CodeLe (hM := hM) (X := X) lt) Codes := by
  intro F _ bad
  have a : Invariant (fun i => t.root (get F i)) := by
    intro _ _ _ _
    apply t.defn <;> code_solve
  have b (i j : Num M) (l : below i j) : lt (get F j) (get F i) :=
    Classical.byContradiction (bad i j l)
  obtain ⟨G,w⟩ := chooseAll (P := fun i => t.root (get F i)) a
    (fun i => t.existsRoot _ _ (b _ _ (self_succ hM i)))
  apply layerInduction t.levels t.last (Layer.bottom _ t.bottom) t.up t.down t.top
    G (fun i => t.actual _ _ (w i))
  exact fun i j l v => t.reflect _ _ _ _ (w i) (w j) v (b i j l)

end Inner
#print axioms Inner.Leading.good

end IHMS2.Internal.Chart
