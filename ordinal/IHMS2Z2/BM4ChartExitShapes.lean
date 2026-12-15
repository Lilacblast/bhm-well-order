import IHMS2Z2.BM4ChartLabelTest
import IHMS2Z2.BM4ChartRangeTransport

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

theorem sourceClass (d : 0 < w) (h) : ∀ p q a, b.ok (b.ops.source p) → b.ok (b.ops.track h p q a) →
      b.ops.classified w h b.ok (b.stream d 0) q := by
  have t : ∀ p q a, b.code (K.ops.source p) → b.code (K.ops.track h p q a) →
      K.ops.classified w h b.code (K.stream w 0) q :=
    fun p q a v t => b.atHorizontal ((K.originalLaw (b.orig p v) (b.marked h p q a t)).small
      fun _ r => r.1)
  have e := b.link
  refine transfer b.trueNat ?_ t
  apply Law.all
  apply Law.all
  apply Law.all
  apply Law.imp (b.proof.app (e.node 0 0 Value.top.up.up))
  apply Law.imp (b.proof.app (e.node 4 h
    (e.join.app Value.top.up.up (e.join.app Value.top.up Value.top))))
  exact e.classified w h (b.streams d 0) b.proof Twin.top.up

theorem readyClass (d : 0 < w) (h) : ∀ p x q a, b.ok (b.ops.ready h p) → b.ops.lt (b.ops.root p) x →
    b.ops.active p (h+1) x → b.ok (b.ops.track h (b.ops.point p x) q a) →
      b.ops.classified w h b.ok (b.stream d 0) q := by
  have t : ∀ p x q a, b.code (K.ops.ready h p) → K.ops.lt (K.ops.root p) x →
    K.ops.active p (h+1) x → b.code (K.ops.track h (K.ops.point p x) q a) →
      K.ops.classified w h b.code (K.stream w 0) q :=
    fun p x q a v l r t => b.atHorizontal (K.afterLaw (b.enabled h p v) l r
      (b.marked h _ q a t))
  have e := b.link
  refine transfer b.trueNat ?_ t
  apply Law.all
  apply Law.all
  apply Law.all
  apply Law.all
  apply Law.imp (b.proof.app (e.node 3 h Value.top.up.up.up))
  apply Law.imp (e.lt.app (e.two.app Value.top.up.up.up) Value.top.up.up)
  apply Law.imp ((e.active (h+1)).app Value.top.up.up.up Value.top.up.up)
  apply Law.imp (b.proof.app (e.node 4 h
    (e.join.app (e.point Value.top.up.up.up Value.top.up.up) (e.join.app Value.top.up Value.top))))
  exact e.classified w h (b.streams d 0) b.proof Twin.top.up


end Board

end Arithmetic
#print axioms Arithmetic.Board.sourceClass
#print axioms Arithmetic.Board.readyClass

end IHMS2.Internal.Chart
