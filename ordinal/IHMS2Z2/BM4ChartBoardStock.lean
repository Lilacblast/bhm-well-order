import IHMS2Z2.BM4ChartStockSemantics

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


variable {K : Tables} {w : Nat}

namespace Board
variable (b : Board M K w)
variable {x y z p q i j k l : Num M}

theorem siteStock (h : Nat) : ∀ p, b.ok (b.ops.geo h p) → b.ops.stock p := by
  have e := b.link
  have t : ∀ p, b.code (K.ops.geo h p) → K.ops.stock p :=
    fun p s => (K.stockIff p).mpr (b.geom h p s).1.bound
  refine transfer b.trueNat ?_ t
  apply Law.all
  exact (b.proof.app (e.node 2 h Value.top)).imp (e.stock Twin.top)

theorem startStock : ∀ p, b.ok (b.ops.beginAt p) → b.ops.stock p := by
  have e := b.link
  have t : ∀ p, b.code (K.ops.beginAt p) → K.ops.stock p :=
    fun p s => (K.stockIff p).mpr (b.start p s).1
  refine transfer b.trueNat ?_ t
  apply Law.all
  exact (b.proof.app (e.node 1 0 Value.top)).imp (e.stock Twin.top)

theorem pointStock : ∀ p x, b.ops.stock p → b.ops.stock (b.ops.point p x) := by
  have e := b.link
  refine transfer b.trueNat ?_ K.stockedAt
  apply Law.all
  apply Law.all
  exact (e.stock Twin.top.up).imp (e.stock.app (e.point Value.top.up Value.top))

theorem readOld (d : 0 < w) (h : Nat) (p) (s : b.ops.stock p) (i) :
    b.ops.admits (h = 0) (b.ops.floor p) (b.stream d h p i) :=
  b.link.stockRead b.trueNat (b.streams d h) (K.readOld w h) _ s i

end Board

end Arithmetic
#print axioms Arithmetic.Board.siteStock
#print axioms Arithmetic.Board.pointStock
#print axioms Arithmetic.Board.readOld

end IHMS2.Internal.Chart
