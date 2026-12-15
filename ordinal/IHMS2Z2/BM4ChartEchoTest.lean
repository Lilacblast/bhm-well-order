import IHMS2Z2.BM4ChartReadRestoration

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

def under (w h : Nat) (k : D) :=
  ∃ j i, O.lt j (O.lit h) ∧ k = O.addr w j i

def crosses (w h : Nat) (a k u : D) :=
  O.category u = O.lit 1 ∨
    O.category u = O.lit 0 ∧ O.under w h k ∧ ¬ O.lt (O.index u) a

def echoAt (w h : Nat) (a k u v : D) :=
  (¬ O.category u = O.lit 1 ∧ ¬ O.crosses w h a k v ∧ u = v) ∨
    O.category u = O.lit 1 ∧ O.crosses w h a k v

def echoes (w h : Nat) (f : D → D → D) (p q a : D) :=
  ∀ i, O.lt i (O.length w p) →
    (∀ j, O.lt j i → ¬ O.category (f p j) = O.lit 1) →
    O.echoAt w h a i (f p i) (f q i)

end Ops

variable {L : Ops Nat} {J : Ops (Num M)}
variable {x y z : Val fullModel B → Nat} {a b c : Val M B → Num M}

variable {t : Val fullModel B → Nat} {d : Val M B → Num M}
open Ops

theorem Bridge.under (e : Bridge L J) (w h) : Rel1 (L.under w h) (J.under w h) := by
  intro _ _ _ _
  unfold Ops.under Ops.addr
  repeat' site_rule e

theorem Bridge.crosses (e : Bridge L J) (w h) :
    Rel3 (L.crosses w h) (J.crosses w h) := by
  intro _ _ _ _ _ _ _ _ _ _
  unfold Ops.crosses category Ops.index
  repeat' first | with_reducible apply Rel1.app (e.under w h) | site_rule e

theorem Bridge.echoes (e : Bridge L J) (w h) {f : Nat → Nat → Nat}
    {g : Num M → Num M → Num M} (r : BinaryFn f g) :
    Rel3 (L.echoes w h f) (J.echoes w h g) := by
  intro _ _ _ _ _ _ _ _ _ _
  unfold Ops.echoes Ops.echoAt Ops.category
  repeat' first | with_reducible apply Rel3.app (e.crosses w h) |
    with_reducible apply e.length | with_reducible apply BinaryFn.app r | site_rule e

end Arithmetic
#print axioms Arithmetic.Bridge.under
#print axioms Arithmetic.Bridge.crosses
#print axioms Arithmetic.Bridge.echoes

end IHMS2.Internal.Chart
