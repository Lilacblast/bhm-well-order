import IHMS2Z2.BM4ChartPhysicalLayer

namespace IHMS2.Internal.Chart

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4
open DiagramFormula (N S NT ST)
open Z2BM4.DiagramColumns (Num Real member column below pair zero succ)
open Z2BM4.DiagramPairing (below_trans below_irrefl below_trichotomy)
variable {M : Structure.{0,0,0,0} sig} {B F G : SortContext sig} {s t : sig.SortSymbol}

namespace Arithmetic
open Mirror FiniteRules
variable {D : Type}

namespace Ops
variable (O : Ops D)

def offset (c i : D) := O.nth (O.two c) (O.join (O.lit 0) i)
def childAt (p c i : D) := O.add (O.root p) (O.offset c i)

def panel (p c : D) :=
  O.offset c (O.lit 0) = O.lit 1 ∧ O.offset c (O.one c) = O.mass p ∧
  ∀ i, O.lt i (O.one c) →
    O.kid 1 p (O.childAt p c i) ∧
    O.offset c (O.next i) = O.add (O.offset c i) (O.span p (O.childAt p c i)) ∧
    O.lt (O.offset c (O.next i)) (O.next (O.mass p)) ∧
    ∀ j, O.lt j i → O.lt (O.offset c j) (O.offset c i)

end Ops

variable {L : Ops Nat} {J : Ops (Num M)}
variable {x y z : Val fullModel B → Nat} {a b c : Val M B → Num M}

variable {t : Val fullModel B → Nat} {d : Val M B → Num M}
open Ops

theorem Bridge.panel (e : Bridge L J) : Rel2 L.panel J.panel := by
  intro _ _ _ _ _ _ _
  unfold Ops.panel childAt Ops.mass root offset Ops.span layout
  repeat' first | with_reducible apply Rel2.app (e.kid 1) | site_rule e

end Arithmetic
#print axioms Arithmetic.Bridge.panel

end IHMS2.Internal.Chart
