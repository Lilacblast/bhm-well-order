import IHMS2Z2.BM4ChartStock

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

theorem stockIff (p) :
    K.ops.stock p ↔ stocked (K.T p) (K.ops.floor p) := by
  unfold Ops.stock Ops.flag stocked T letter
  refine forall_congr' fun j => forall_congr' fun i => ?_
  change (∀ r, K.one (K.ops.cell p j i) = r+1 → r < K.ops.floor p) ↔ _
  cases K.one (K.ops.cell p j i) <;> simp [old]

theorem readOld (w h p) (s : K.ops.stock p) (i) :
    K.ops.admits (h = 0) (K.ops.floor p) (K.stream w h p i) := by
  have a : old (K.ops.floor p) (K.letters w h p i) := stockedCode ((K.stockIff ..).mp s)
  have t : h = 0 → Field.raw (K.letters w h p i) := by
    rintro rfl
    simp only [letters,strand,code,Nat.not_lt_zero,if_false]
    exact K.origin ..
  unfold stream
  cases e : K.letters w h p i with
  | num n => exact .inr (.inl ⟨n,rfl⟩)
  | tag r n => exact .inl ⟨r,n,by rw [e] at a;exact a,rfl⟩
  | star n => exact .inr (.inr ⟨fun h => by rw [e] at t;exact t h,n,rfl⟩)

theorem stockedAt (p i) :
    K.ops.stock p → K.ops.stock (K.ops.point p i) := by
  rw [K.stockIff,K.stockIff,K.pointT,K.pointF]
  exact id

end Tables
end Arithmetic

#print axioms Arithmetic.Tables.stockIff
#print axioms Arithmetic.Tables.readOld

end IHMS2.Internal.Chart
