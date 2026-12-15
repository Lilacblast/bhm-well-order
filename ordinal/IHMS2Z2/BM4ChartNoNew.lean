import IHMS2Z2.BM4ChartDescendingLevel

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

namespace Tables
variable (K : Tables)
variable {p q i j k h l w x y z n r : Nat}

theorem plainExit (l : 0 < h) (g : K.Geo w (h+1) p)
    (e : K.ops.exit p h x) (u : K.ops.plain p (K.ops.lit h) x) :
    K.ops.rises p h (K.ops.root p) x := by
  have a := g.1.active.lower (show 1 ≤ h+1 by omega)
  have z := (K.gateIff ..).mp e.2.2
  have m := ((g.2.tree a x).mp ⟨a.1,priorRows z.1 l,e.2.1⟩).2
  have t := g.1.positive.interior h (Nat.lt_succ_self _) x e.1 m z
  have r := g.1.positive.base h (Nat.lt_succ_self _)
  have c : keys (K.T p) h (K.ops.root p) = 1 := by rw [keys,r];rfl
  have v := (K.numberIff p h x).mp u
  apply (K.risesIff ..).mpr
  refine Nat.lt_of_le_of_ne (by omega) ?_
  intro eq
  have both := pairedNum (show 0 < keys (K.T p) h (K.ops.root p) by omega) v eq
  exact t (both.symm.trans r)
end Tables

namespace Board
variable {K : Tables} {w : Nat} (b : Board M K w)


theorem upperRise (h) (l : 0 < h) : ∀ p x, b.ok (b.ops.geo (h+1) p) → b.ops.exit p h x →
    b.ops.plain p (b.ops.lit h) x → b.ops.rises p h (b.ops.root p) x := by
  have t : ∀ p x, b.code (K.ops.geo (h+1) p) → K.ops.exit p h x →
    K.ops.plain p (K.ops.lit h) x → K.ops.rises p h (K.ops.root p) x :=
    fun p _ g => K.plainExit l (b.geom _ p g)
  have e := b.link
  refine transfer b.trueNat ?_ t
  apply Law.all
  apply Law.all
  apply Law.imp (b.proof.app (e.node 2 (h+1) Value.top.up))
  apply Law.imp (e.exit h Twin.top.up Twin.top)
  apply Law.imp ((e.one.app (e.cell Value.top.up (e.lit h) Value.top)).eq (e.lit 0))
  exact e.rises h Value.top.up (e.two.app Value.top.up) Value.top

end Board

end Arithmetic
#print axioms Arithmetic.Tables.plainExit
#print axioms Arithmetic.Board.upperRise

end IHMS2.Internal.Chart
