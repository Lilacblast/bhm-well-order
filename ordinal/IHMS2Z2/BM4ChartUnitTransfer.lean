import IHMS2Z2.BM4ChartUnitLinks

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


theorem ascend (h) : ∀ p x, b.ok (b.ops.ready h p) → b.ops.kid h p x →
    b.ops.rises p h (b.ops.root p) x → b.ops.unitAt h p x := by
  have t : ∀ p x, b.code (K.ops.ready h p) → K.ops.kid h p x →
    K.ops.rises p h (K.ops.root p) x → K.ops.unitAt h p x :=
    fun p _ v => K.ascend (b.enabled h p v)
  have e := b.link
  refine transfer b.trueNat ?_ t
  apply Law.all
  apply Law.all
  apply Law.imp (b.proof.app (e.node 3 h Value.top.up))
  apply Law.imp (e.kid h Twin.top.up Twin.top)
  exact (e.rises h Value.top.up (e.two.app Value.top.up) Value.top).imp (e.unitAt h Twin.top.up Twin.top)

theorem unitKid (h) : ∀ p x, b.ops.unitAt h p x → b.ops.kid (h+1) p x := by
  have t : ∀ p x, K.ops.unitAt h p x → K.ops.kid (h+1) p x :=
    fun _ _ => K.unitKid
  have e := b.link
  refine transfer b.trueNat ?_ t
  apply Law.all
  apply Law.all
  exact (e.unitAt h Twin.top.up Twin.top).imp (e.kid (h+1) Twin.top.up Twin.top)

theorem unitVisit (h) : ∀ p x y, b.ops.unitAt h p x →
    b.ops.revisit h (b.ops.point p x) y → b.ops.unitAt h p y := by
  have t : ∀ p x y, K.ops.unitAt h p x →
    K.ops.revisit h (K.ops.point p x) y → K.ops.unitAt h p y :=
    fun _ _ _ => K.unitVisit
  have e := b.link
  refine transfer b.trueNat ?_ t
  apply Law.all
  apply Law.all
  apply Law.all
  apply Law.imp (e.unitAt h Twin.top.up.up Twin.top.up)
  exact ((e.revisit h).app (e.point Value.top.up.up Value.top.up) Value.top).imp
    (e.unitAt h Twin.top.up.up Twin.top)

theorem unitExit (h) : ∀ p x y, b.ops.unitAt h p x →
    b.ops.exit (b.ops.point p x) h y → b.ops.exit p h y := by
  have t : ∀ p x y, K.ops.unitAt h p x →
    K.ops.exit (K.ops.point p x) h y → K.ops.exit p h y :=
    fun _ _ _ => K.unitExit
  have e := b.link
  refine transfer b.trueNat ?_ t
  apply Law.all
  apply Law.all
  apply Law.all
  apply Law.imp (e.unitAt h Twin.top.up.up Twin.top.up)
  exact ((e.exit h).app (e.point Value.top.up.up Value.top.up) Value.top).imp
    (e.exit h Twin.top.up.up Twin.top)

theorem unitRepeat (h) : ∀ p x y, b.ops.unitAt h p x →
    b.ops.exit (b.ops.point p x) h y → b.ops.rises p h (b.ops.root p) y →
    ¬b.ops.rises p h x y → b.ops.unitAt h p y := by
  have t : ∀ p x y, K.ops.unitAt h p x →
    K.ops.exit (K.ops.point p x) h y → K.ops.rises p h (K.ops.root p) y →
    ¬K.ops.rises p h x y → K.ops.unitAt h p y :=
    fun _ _ _ => K.unitRepeat
  have e := b.link
  refine transfer b.trueNat ?_ t
  apply Law.all
  apply Law.all
  apply Law.all
  apply Law.imp (e.unitAt h Twin.top.up.up Twin.top.up)
  apply Law.imp ((e.exit h).app (e.point Value.top.up.up Value.top.up) Value.top)
  apply Law.imp (e.rises h Value.top.up.up (e.two.app Value.top.up.up) Value.top)
  exact (e.rises h Value.top.up.up Value.top.up Value.top).neg.imp
    (e.unitAt h Twin.top.up.up Twin.top)

end Board

end Arithmetic
#print axioms Arithmetic.Board.ascend
#print axioms Arithmetic.Board.unitKid
#print axioms Arithmetic.Board.unitVisit
#print axioms Arithmetic.Board.unitExit
#print axioms Arithmetic.Board.unitRepeat

end IHMS2.Internal.Chart
