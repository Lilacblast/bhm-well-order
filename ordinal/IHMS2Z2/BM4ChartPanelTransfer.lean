import IHMS2Z2.BM4ChartSiblingDepth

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
variable {K : Tables} {w : Nat} (b : Board M K w)


theorem panels : ∀ p, b.ok (b.ops.geo 1 p) → ∃ c, b.ops.panel p c := by
  have t : ∀ p, b.code (K.ops.geo 1 p) → ∃ c, K.ops.panel p c :=
    fun p h => K.offsets (b.geom 1 p h)
  have e := b.link
  refine transfer b.trueNat ?_ t
  apply Law.all
  apply Law.imp (b.proof.app (e.node 2 1 Value.top))
  apply Law.ex
  exact e.panel Twin.top.up Twin.top

theorem kidFields :
    ∀ p x, b.ok (b.ops.geo 1 p) → b.ops.kid 1 p x →
      b.ops.plain p (b.ops.lit 0) x ∧ b.ops.load p (b.ops.lit 0) x = b.ops.lit 1 ∧
      b.ops.lt (b.ops.lit 0) (b.ops.span p x) ∧
      ∀ i, b.ops.lt (b.ops.lit 0) i → b.ops.lt i (b.ops.span p x) →
        b.ops.plain p (b.ops.lit 0) (b.ops.add x i) ∧
        b.ops.lt (b.ops.lit 1) (b.ops.load p (b.ops.lit 0) (b.ops.add x i)) := by
  have t :
    ∀ p x, b.code (K.ops.geo 1 p) → K.ops.kid 1 p x →
      K.ops.plain p (K.ops.lit 0) x ∧ K.ops.load p (K.ops.lit 0) x = K.ops.lit 1 ∧
      K.ops.lt (K.ops.lit 0) (K.ops.span p x) ∧
      ∀ i, K.ops.lt (K.ops.lit 0) i → K.ops.lt i (K.ops.span p x) →
        K.ops.plain p (K.ops.lit 0) (K.ops.add x i) ∧
        K.ops.lt (K.ops.lit 1) (K.ops.load p (K.ops.lit 0) (K.ops.add x i)) :=
    fun p _ h g => K.siblingDepth (b.geom 1 p h) g
  have e := b.link
  refine transfer b.trueNat ?_ t
  apply Law.all
  apply Law.all
  apply Law.imp (b.proof.app (e.node 2 1 Value.top.up))
  apply Law.imp (e.kid 1 Twin.top.up Twin.top)
  unfold Ops.plain Ops.flag Ops.load Ops.span Ops.layout
  repeat' site_rule e

theorem kidOrder (d : 0 < w) :
    ∀ p x y, b.ok (b.ops.geo 1 p) → b.ops.kid 1 p x → b.ops.kid 1 p y →
      b.ops.lt x y → ¬ b.strict d 0 (b.ops.point p x) (b.ops.point p y) := by
  have t : ∀ p x y, b.code (K.ops.geo 1 p) → K.ops.kid 1 p x → K.ops.kid 1 p y →
      K.ops.lt x y → ¬ IHMS2.Field.Lex (K.text w 0 (K.ops.point p x))
        (K.text w 0 (K.ops.point p y)) :=
    fun p _ _ h => K.siblingOrder (b.geom 1 p h)
  have e := b.link
  refine transfer b.trueNat ?_ t
  apply Law.all
  apply Law.all
  apply Law.all
  apply Law.imp (b.proof.app (e.node 2 1 Value.top.up.up))
  apply Law.imp (e.kid 1 Twin.top.up.up Twin.top.up)
  apply Law.imp (e.kid 1 Twin.top.up.up Twin.top)
  apply Law.imp (e.lt Twin.top.up Twin.top)
  exact ((b.strictLaw d 0).app (e.point Value.top.up.up Value.top.up)
    (e.point Value.top.up.up Value.top)).neg

end Board
end Arithmetic
#print axioms Arithmetic.Board.panels
#print axioms Arithmetic.Board.kidFields
#print axioms Arithmetic.Board.kidOrder

end IHMS2.Internal.Chart
