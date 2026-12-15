import IHMS2Z2.BM4ChartPositionLaws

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


theorem pullExit (h) : ∀ p x y, b.ops.active p (h+1) x →
    b.ops.exit (b.ops.point p x) h y → b.ops.exit p h y := by
  have e := b.link
  refine transfer b.trueNat ?_ (K.pullExit h)
  apply Law.all
  apply Law.all
  apply Law.all
  exact ((e.active (h+1)).app Value.top.up.up Value.top.up).imp
    (((e.exit h).app (e.point Value.top.up.up Value.top.up) Value.top).imp
      ((e.exit h).app Value.top.up.up Value.top))

theorem lowerActive (h) : ∀ p x, b.ops.active p (h+1) x → b.ops.active p h x := by
  refine transfer b.trueNat ?_ (K.lowerActive h)
  exact Law.all (Law.all ((b.link.active (h+1) Twin.top.up Twin.top).imp
    (b.link.active h Twin.top.up Twin.top)))

theorem readyStock (h : Nat) : ∀ p, b.ok (b.ops.ready h p) → b.ops.stock p := by
  have e := b.link
  have t : ∀ p, b.code (K.ops.ready h p) → K.ops.stock p :=
    fun p s => (K.stockIff p).mpr (b.enabled h p s).stock
  refine transfer b.trueNat ?_ t
  apply Law.all
  exact (b.proof.app (e.node 3 h Value.top)).imp (e.stock Twin.top)

theorem originalPlain : ∀ p, b.ok (b.ops.source p) → ∀ j x, b.ops.plain p j x := by
  have e := b.link
  have t : ∀ p, b.code (K.ops.source p) → ∀ j x, K.ops.plain p j x :=
    fun p u => K.originalPlain (b.orig p u)
  refine transfer b.trueNat ?_ t
  apply Law.all
  apply Law.imp (b.proof.app (e.node 0 0 Value.top))
  unfold Ops.plain Ops.flag
  repeat' site_rule e

theorem trackedExit (h) : ∀ p q a x, b.ok (b.ops.track h p q a) → b.ops.exit q h x →
    b.ops.exit p h x ∧ b.ops.active p h x ∧
    b.ops.flag p (b.ops.lit h) x = b.ops.flag q (b.ops.lit h) x := by
  have e := b.link
  have t : ∀ p q a x, b.code (K.ops.track h p q a) → K.ops.exit q h x →
      K.ops.exit p h x ∧ K.ops.active p h x ∧
      K.ops.flag p (K.ops.lit h) x = K.ops.flag q (K.ops.lit h) x := by
    intro p q a x k v
    have g := b.marked h p q a k
    obtain ⟨s,r⟩ := K.trackedExit g v
    exact ⟨s,r,congrArg K.one (K.atCell g r (Nat.le_refl _))⟩
  refine transfer b.trueNat ?_ t
  apply Law.all
  apply Law.all
  apply Law.all
  apply Law.all
  apply Law.imp (b.proof.app (e.node 4 h
    (e.join.app Value.top.up.up.up (e.join.app Value.top.up.up Value.top.up))))
  apply Law.imp ((e.exit h).app Value.top.up.up Value.top)
  apply Law.and ((e.exit h).app Value.top.up.up.up Value.top)
  apply Law.and ((e.active h).app Value.top.up.up.up Value.top)
  unfold Ops.flag
  repeat' site_rule e

end Board

end Arithmetic
#print axioms Arithmetic.Board.readyStock
#print axioms Arithmetic.Board.pullExit
#print axioms Arithmetic.Board.lowerActive
#print axioms Arithmetic.Board.originalPlain
#print axioms Arithmetic.Board.trackedExit

end IHMS2.Internal.Chart
