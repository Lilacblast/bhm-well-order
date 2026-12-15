import IHMS2Z2.BM4ChartProjectionProgram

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

def lengths (p : D) :=
  ∀ x, O.lt x (O.width p) →
    O.lt (O.lit 0) (O.span p x) ∧ ¬ O.lt (O.width p) (O.add x (O.span p x)) ∧
    (∀ y, O.lt x y → O.lt y (O.add x (O.span p x)) → O.rises p 0 x y) ∧
    (O.lt (O.add x (O.span p x)) (O.width p) → ¬ O.rises p 0 x (O.add x (O.span p x)))

/-- All physical columns, including the implicit zero extension, are specified.
    Only lengths at occupied columns matter. -/
def startSheet (size : D → D) (dataAt : D → D → D) (i p : D) :=
  O.lt (O.lit 0) (O.width p) ∧ O.root p = O.lit 0 ∧ O.floor p = O.lit 0 ∧
  O.width p = size i ∧ O.lengths p ∧
  ∀ j x, O.cell p j x = O.join (O.lit 0) (dataAt i (O.join j x))

def seeds (size : D → D) (dataAt : D → D → D) (p : D) := ∃ i, O.startSheet size dataAt i p

end Ops

variable {L : Ops Nat} {J : Ops (Num M)}
variable {x y z : Val fullModel B → Nat} {a b c : Val M B → Num M}

variable {t : Val fullModel B → Nat} {d : Val M B → Num M}
open Ops

theorem Bridge.lengths (e : Bridge L J) : Rel1 L.lengths J.lengths := by
  intro B x a t
  unfold Ops.lengths width layout span
  repeat' first | with_reducible apply Law.neg | with_reducible apply Bridge.rises e _ | site_rule e

variable {s : Nat → Nat} {q : Nat → Nat → Nat} {f : Num M → Num M}
  {g : Num M → Num M → Num M}

theorem Bridge.startSheet (e : Bridge L J) (i : Unary s f) (j : BinaryFn q g) :
    Rel2 (L.startSheet s q) (J.startSheet f g) := by
  intro B x y a b u v
  unfold Ops.startSheet width layout root floor
  repeat' first | with_reducible apply Rel1.app e.lengths | with_reducible apply Unary.app i | with_reducible apply BinaryFn.app j | site_rule e

theorem Bridge.seeds (e : Bridge L J) (i : Unary s f) (j : BinaryFn q g) :
    Rel1 (L.seeds s q) (J.seeds f g) := by
  intro B x a v
  exact Law.ex (f:=fun t y => L.startSheet s q y (x t)) (g:=fun t y => J.startSheet f g y (a t))
    (e.startSheet i j Twin.top v.up)

end Arithmetic
#print axioms Arithmetic.Bridge.seeds

end IHMS2.Internal.Chart
