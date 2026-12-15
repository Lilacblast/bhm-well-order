import IHMS2Z2.BM4ChartRootTransfer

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


theorem Bridge.pairing {K : Tables} {J : Ops (Num M)}
    (e : Bridge K.ops J) (t : TrueArithmetic M) :
    (∀ i j, J.one (J.join i j) = i) ∧ (∀ i j, J.two (J.join i j) = j) ∧
      (∀ x, J.join (J.one x) (J.two x) = x) := by
  apply transfer (p := (∀ i j, K.ops.one (K.ops.join i j) = i) ∧
    (∀ i j, K.ops.two (K.ops.join i j) = j) ∧
    (∀ x, K.ops.join (K.ops.one x) (K.ops.two x) = x)) t
  · repeat' site_rule e
  exact ⟨K.first,K.second,K.split⟩

variable {K : Tables} {w : Nat}

namespace Board
variable (b : Board M K w)
variable {x y z p q i j k l : Num M}

@[simp] theorem fstJoin (x y) : b.ops.one (b.ops.join x y) = x :=
  (b.link.pairing b.trueNat).1 x y
@[simp] theorem sndJoin (x y) : b.ops.two (b.ops.join x y) = y :=
  (b.link.pairing b.trueNat).2.1 x y
@[simp] theorem joinParts (x) : b.ops.join (b.ops.one x) (b.ops.two x) = x :=
  (b.link.pairing b.trueNat).2.2 x

theorem recover (x) :
    b.ops.join (b.ops.category x) (b.ops.join (b.ops.index x) (b.ops.payload x)) = x := by
  simp only [Ops.category,Ops.index,Ops.payload,b.joinParts]

theorem fields :
    x = y ↔ b.ops.category x = b.ops.category y ∧ b.ops.index x = b.ops.index y ∧
      b.ops.payload x = b.ops.payload y := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl,rfl⟩
  rintro ⟨f,g,h⟩
  exact (b.recover x).symm.trans (by rw [f,g,h,b.recover])

end Board

end Arithmetic
#print axioms Arithmetic.Bridge.pairing
#print axioms Arithmetic.Board.fields

end IHMS2.Internal.Chart
