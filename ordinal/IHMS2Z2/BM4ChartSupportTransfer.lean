import IHMS2Z2.BM4ChartCommonProjection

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


open IHMS2.Copies IHMS2.Marked IHMS2.Field IHMS2.Field.Letter
open IHMS2.Spine IHMS2.Link

theorem Tables.sameSupport (K : Tables) {w h p q n} (k : K.Track w h p q n) (x) :
    K.ops.active p h x ↔ K.ops.active q h x := by
  have d := (K.chart k).2.2.2
  have a := onTree.mp d.root
  have u : support (K.E w p) (K.T p) h (K.ops.root p) =
      support (K.E w p) (K.T q) h (K.ops.root p) := (relLevel d k.high a).supp
  rw [K.supportIff w,K.supportIff w,k.root,k.layout,u]

namespace Board
variable {K : Tables} {w : Nat} (b : Board M K w)


theorem sameSupport (h : Nat) : ∀ p q a x, b.ok (b.ops.track h p q a) →
    (b.ops.active p h x ↔ b.ops.active q h x) := by
  have e := b.link
  have t : ∀ p q a x, b.code (K.ops.track h p q a) →
      (K.ops.active p h x ↔ K.ops.active q h x) :=
    fun p q a x v => K.sameSupport (b.marked h p q a v) x
  refine transfer b.trueNat ?_ t
  apply Law.all
  apply Law.all
  apply Law.all
  apply Law.all
  apply Law.imp (b.proof.app (e.node 4 h
    (e.join.app Value.top.up.up.up (e.join.app Value.top.up.up Value.top.up))))
  exact ((e.active h).app Value.top.up.up.up Value.top).iff
    ((e.active h).app Value.top.up.up Value.top)

theorem fixedCell (h j : Nat) (l : h ≤ j) : ∀ p q a x, b.ok (b.ops.track h p q a) →
    b.ops.active p h x → b.ops.cell p (b.ops.lit j) x = b.ops.cell q (b.ops.lit j) x := by
  have e := b.link
  have t : ∀ p q a x, b.code (K.ops.track h p q a) →
      K.ops.active p h x → K.ops.cell p (K.ops.lit j) x = K.ops.cell q (K.ops.lit j) x :=
    fun p q a _ v k => K.atCell (b.marked h p q a v) k l
  refine transfer b.trueNat ?_ t
  apply Law.all
  apply Law.all
  apply Law.all
  apply Law.all
  apply Law.imp (b.proof.app (e.node 4 h
    (e.join.app Value.top.up.up.up (e.join.app Value.top.up.up Value.top.up))))
  apply Law.imp ((e.active h).app Value.top.up.up.up Value.top)
  exact (e.cell Value.top.up.up.up (e.lit j) Value.top).eq
    (e.cell Value.top.up.up (e.lit j) Value.top)

end Board

end Arithmetic
#print axioms Arithmetic.Tables.sameSupport
#print axioms Arithmetic.Board.sameSupport
#print axioms Arithmetic.Board.fixedCell

end IHMS2.Internal.Chart
