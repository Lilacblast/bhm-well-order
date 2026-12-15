import IHMS2Z2.BM4ChartPhysicalBottom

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

/-- Same active height with no dip. Higher cells may differ in BHM. -/
def revisit (h : Nat) (p x : D) :=
  O.lt (O.root p) x ∧ O.active p h x ∧
  ¬ O.rises p h (O.root p) x ∧
  (∀ z, O.On p h z x → ¬ O.lt z (O.root p) → ¬ O.rises p h z (O.root p))

def earlierAt (h : Nat) (p y x : D) :=
  O.revisit h p x ∧ O.lt x y ∧ O.On p h x y

def firstReturn (h : Nat) (p x : D) :=
  O.revisit h p x ∧ ∀ z, ¬ O.earlierAt h p x z

end Ops

variable {L : Ops Nat} {J : Ops (Num M)}
variable {x y z : Val fullModel B → Nat} {a b c : Val M B → Num M}

variable {t : Val fullModel B → Nat} {d : Val M B → Num M}
open Ops

theorem Bridge.revisit (e : Bridge L J) (h) : Rel2 (L.revisit h) (J.revisit h) := by
  intro _ _ _ _ _ _ _
  unfold Ops.revisit Ops.rises Ops.smaller Ops.root
  repeat' first | with_reducible apply Rel2.app (e.active h) | site_rule e

theorem Bridge.earlierAt (e : Bridge L J) (h) :
    Rel3 (L.earlierAt h) (J.earlierAt h) := by
  intro _ _ _ _ _ _ _ _ _ _
  unfold Ops.earlierAt
  repeat' first | with_reducible apply Rel2.app (e.revisit h) | site_rule e

theorem Bridge.firstReturn (e : Bridge L J) (h) :
    Rel2 (L.firstReturn h) (J.firstReturn h) := by
  intro _ _ _ _ _ _ _
  unfold Ops.firstReturn
  repeat' first | with_reducible apply Rel2.app (e.revisit h) |
    with_reducible apply Rel3.app (e.earlierAt h) | site_rule e

end Arithmetic
#print axioms Arithmetic.Bridge.revisit
#print axioms Arithmetic.Bridge.earlierAt
#print axioms Arithmetic.Bridge.firstReturn

end IHMS2.Internal.Chart
