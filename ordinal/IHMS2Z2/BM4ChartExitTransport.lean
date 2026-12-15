import IHMS2Z2.BM4ChartExitInheritance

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


namespace Board

variable {K : Tables} {w h i : Nat} (b : Board M K w)

theorem exitBare (l : i < h) : ∀ p q x, b.ops.bare h p q → b.ops.exit q i x →
    b.ops.exit p i x := by
  have f : ∀ p q x, K.ops.bare h p q → K.ops.exit q i x → K.ops.exit p i x :=
    fun _ _ _ => K.exitBare l
  refine transfer b.trueNat ?_ f
  exact Law.all (Law.all (Law.all
    ((b.link.bare h Twin.top.up.up Twin.top.up).imp
      ((b.link.exit i Twin.top.up Twin.top).imp (b.link.exit i Twin.top.up.up Twin.top)))))

theorem exitLift (l : i ≤ h) : ∀ p q x, b.ops.lift h p q → b.ops.exit q i x →
    b.ops.exit p i x := by
  have f : ∀ p q x, K.ops.lift h p q → K.ops.exit q i x → K.ops.exit p i x :=
    fun _ _ _ => K.exitLift l
  refine transfer b.trueNat ?_ f
  exact Law.all (Law.all (Law.all
    ((b.link.lift h Twin.top.up.up Twin.top.up).imp
      ((b.link.exit i Twin.top.up Twin.top).imp (b.link.exit i Twin.top.up.up Twin.top)))))

theorem flagged (h) : ∀ p q x n,
    b.ops.lift h p q → b.ops.exit p h x → b.ops.flag q (b.ops.lit h) x = b.ops.next n →
      b.ops.flag p (b.ops.lit h) x = b.ops.next n ∨
      (b.ops.plain p (b.ops.lit h) x ∧ ¬ b.ops.rises p h (b.ops.root p) x ∧ b.ops.floor p = n) := by
  have f : ∀ p q x n,
      K.ops.lift h p q → K.ops.exit p h x → K.ops.flag q (K.ops.lit h) x = K.ops.next n →
      K.ops.flag p (K.ops.lit h) x = K.ops.next n ∨
      (K.ops.plain p (K.ops.lit h) x ∧ ¬ K.ops.rises p h (K.ops.root p) x ∧ K.ops.floor p = n) :=
    fun _ _ _ _ => K.flagged
  refine transfer b.trueNat ?_ f
  have e := b.link
  apply Law.all
  apply Law.all
  apply Law.all
  apply Law.all
  apply Law.imp (e.lift h Twin.top.up.up.up Twin.top.up.up)
  apply Law.imp (e.exit h Twin.top.up.up.up Twin.top.up)
  unfold Ops.plain Ops.flag Ops.floor Ops.root
  repeat' first | with_reducible apply Law.neg | with_reducible apply Bridge.rises e _ | site_rule e

theorem lit_ne (l : i < h) : b.ops.lit i ≠ b.ops.lit h :=
  transfer (p := ¬ K.ops.lit i = K.ops.lit h) b.trueNat
    (((b.link.lit i).eq (b.link.lit h)).neg) (Nat.ne_of_lt l)
end Board

end Arithmetic
#print axioms Arithmetic.Board.flagged
#print axioms Arithmetic.Board.exitBare
#print axioms Arithmetic.Board.exitLift

end IHMS2.Internal.Chart
