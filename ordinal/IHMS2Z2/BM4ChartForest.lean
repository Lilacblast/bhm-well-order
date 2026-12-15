import IHMS2Z2.BM4ChartSorted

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

variable {A B C : Obj hM X → Prop}
variable {E H : Obj hM X → Obj hM X → Prop}
variable {F Y Z : Obj hM X}


structure Tower (E : Obj hM X → Obj hM X → Prop) (family : Obj hM X → Prop) where
  levels : Nat → Layer hM X
  last : Nat
  bottom : (levels 0).Bottom
  up : ∀ i, i < last → (levels i).Up (levels (i+1))
  down : ∀ i, i < last → (levels i).Down (levels (i+1))
  top : (levels last).Top
  roots : Obj hM X → Obj hM X
  defn : Action roots
  actual : ∀ t, family t → ∀ x, Word.In (roots t) x → (levels 0).actual x
  sorted : ∀ t, family t → Word.Sorted (levels 0).obs.V (roots t)
  reflect : ∀ s t, family s → family t →
    Word.Weak (levels 0).obs.V (roots s) (roots t) → E s t

theorem Tower.forest (t : Tower E A) : Well E A := by
  intro F m b
  have trees := layerInduction t.levels t.last (Layer.bottom _ t.bottom) t.up t.down t.top
  obtain ⟨G,g⟩ := tabulate (f := fun i => t.roots (row F i)) (by apply t.defn;code_solve)
  let D := (t.levels 0).obs
  refine Word.words (F := G) D.vDef D.vt ?_ trees ?_ ?_
  · intro i
    rw [g]
    exact t.sorted _ (m i)
  · intro i x u
    rw [g] at u
    exact t.actual _ (m i) _ u
  intro i j l r
  rw [g,g] at r
  exact b i j l (t.reflect _ _ (m i) (m j) r)

end Inner
#print axioms Inner.Tower.forest

end IHMS2.Internal.Chart
