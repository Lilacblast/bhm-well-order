import IHMS2Z2.BM4ChartReturnSegments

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


theorem visitMoves (h) : ∀ p q a x, b.ok (b.ops.track h p q a) →
      (b.ops.revisit h p x ↔ b.ops.revisit h q x) := by
  have t : ∀ p q a x, b.code (K.ops.track h p q a) →
      (K.ops.revisit h p x ↔ K.ops.revisit h q x) :=
    fun p q a x v => K.visitTrack (b.marked h p q a v) x
  have e := b.link
  refine transfer b.trueNat ?_ t
  apply Law.all
  apply Law.all
  apply Law.all
  apply Law.all
  apply Law.imp (b.proof.app (e.node 4 h
    (e.join.app Value.top.up.up.up (e.join.app Value.top.up.up Value.top.up))))
  exact ((e.revisit h).app Value.top.up.up.up Value.top).iff
    ((e.revisit h).app Value.top.up.up Value.top)

theorem priorMoves (h) : ∀ p q a y x, b.ok (b.ops.track h p q a) → b.ops.active p h y →
      (b.ops.earlierAt h p y x ↔ b.ops.earlierAt h q y x) := by
  have t : ∀ p q a y x, b.code (K.ops.track h p q a) → K.ops.active p h y →
      (K.ops.earlierAt h p y x ↔ K.ops.earlierAt h q y x) :=
    fun p q a _ x v s => K.earlierTrack (b.marked h p q a v) s x
  have e := b.link
  refine transfer b.trueNat ?_ t
  apply Law.all
  apply Law.all
  apply Law.all
  apply Law.all
  apply Law.all
  apply Law.imp (b.proof.app (e.node 4 h
    (e.join.app Value.top.up.up.up.up (e.join.app Value.top.up.up.up Value.top.up.up))))
  apply Law.imp ((e.active h).app Value.top.up.up.up.up Value.top.up)
  exact (readPair (e.earlierAt h) Value.top.up.up.up.up Value.top.up Twin.top).iff
    (readPair (e.earlierAt h) Value.top.up.up.up Value.top.up Twin.top)

theorem visitInside (h) : ∀ p x y, b.ops.revisit h p x →
      (b.ops.revisit h (b.ops.point p x) y ↔ b.ops.revisit h p y ∧ b.ops.earlierAt h p y x) := by
  have t : ∀ p x y, K.ops.revisit h p x →
      (K.ops.revisit h (K.ops.point p x) y ↔ K.ops.revisit h p y ∧ K.ops.earlierAt h p y x) :=
    fun _ _ _ s => K.visitFocus w s
  have e := b.link
  refine transfer b.trueNat ?_ t
  apply Law.all
  apply Law.all
  apply Law.all
  apply Law.imp ((e.revisit h).app Value.top.up.up Value.top.up)
  apply Law.iff ((e.revisit h).app (e.point Value.top.up.up Value.top.up) Value.top)
  exact ((e.revisit h).app Value.top.up.up Value.top).and
    (readPair (e.earlierAt h) Value.top.up.up Value.top Twin.top.up)

theorem priorInside (h) : ∀ p x y z, b.ops.firstReturn h p x → b.ops.revisit h (b.ops.point p x) y →
      (b.ops.earlierAt h p y z ↔ z = x ∨ b.ops.earlierAt h (b.ops.point p x) y z) := by
  have t : ∀ p x y z, K.ops.firstReturn h p x → K.ops.revisit h (K.ops.point p x) y →
      (K.ops.earlierAt h p y z ↔ z = x ∨ K.ops.earlierAt h (K.ops.point p x) y z) :=
    fun _ _ _ _ t s => K.earlierSplit w t s _
  have e := b.link
  refine transfer b.trueNat ?_ t
  apply Law.all
  apply Law.all
  apply Law.all
  apply Law.all
  apply Law.imp ((e.firstReturn h).app Value.top.up.up.up Value.top.up.up)
  apply Law.imp ((e.revisit h).app (e.point Value.top.up.up.up Value.top.up.up) Value.top.up)
  apply Law.iff (readPair (e.earlierAt h) Value.top.up.up.up Value.top.up Twin.top)
  exact (Twin.top.eq Twin.top.up.up).or
    (readPair (e.earlierAt h) (e.point Value.top.up.up.up Value.top.up.up) Value.top.up Twin.top)

end Board

end Arithmetic
#print axioms Arithmetic.Board.visitMoves
#print axioms Arithmetic.Board.priorMoves
#print axioms Arithmetic.Board.visitInside
#print axioms Arithmetic.Board.priorInside

end IHMS2.Internal.Chart
