import IHMS2Z2.BM4ChartBoundarySeparator
import IHMS2Z2.BM4ChartBoardStock

namespace IHMS2.Internal.Chart

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4
open DiagramFormula (N S NT ST)
open Z2BM4.DiagramColumns (Num Real member column below pair zero succ)
open Z2BM4.DiagramPairing (below_trans below_irrefl below_trichotomy)
variable {M : Structure.{0,0,0,0} sig} {B F G : SortContext sig} {s t : sig.SortSymbol}

open OrdinalChart (Code IsWellOrder InitialIso Below)
open OrdinalTypes (Label OrdType typeOf)
variable {hM : Theory.Models M Z2}

open OP Machine Inner Mirror
open Inner.Word Inner.Letter
namespace Arithmetic.Board
variable {X : Real M} {K : Tables} {w : Nat} (b : Board (model hM X) K w)
variable {i j k l n m x y z p q : Num M}
variable {f g : OrdType hM → Num M} {U V : OrdType hM → Obj hM X}
variable {P Q R A B : Obj hM X}

variable (d : 0 < w)

@[simp] theorem glyphTag (i n : Num M) : b.glyph (b.ops.sym 0 i n) = ticket hM X i n := by
  rw [b.ofSym]
  rfl

@[simp] theorem glyphNumber (n : Num M) :
    b.glyph (b.ops.sym 2 (b.ops.lit 0) n) = num hM X n := by
  rw [b.ofSym]
  rfl

@[simp] theorem glyphStar (n : Num M) :
    b.glyph (b.ops.sym 1 (b.ops.lit 0) n) =
      field (succ (zero M)) (token hM X (zero M)) n := by
  rw [b.ofSym]
  rfl

theorem rawLine (s : b.ops.stock p) (c : b.ops.floor p = Tape.count P) :
    Grid.Plain P (b.line d 0 p) := by
  intro i _
  rw [b.lineItem]
  rcases b.readOld d 0 p s i with ⟨r,t,l,u⟩|⟨n,u⟩|⟨h,_⟩
  · exact .inl ⟨r,t,c ▸ l,by rw [u,b.glyphTag]⟩
  · exact .inr ⟨n,by rw [u,b.glyphNumber]⟩
  exact (h rfl).elim

theorem typed (h : Nat) (s : b.ops.stock p) (c : b.ops.floor p = Tape.count P) :
    Tape.Typed P (b.line d h p) := by
  intro i _
  rw [b.lineItem]
  rcases b.readOld d h p s i with ⟨r,t,l,u⟩|⟨n,u⟩|⟨_,n,u⟩
  · apply fit
    exact .inl ⟨r,t,c ▸ l,by rw [u,b.glyphTag]⟩
  · apply fit
    exact .inr ⟨n,by rw [u,b.glyphNumber]⟩
  have nz := Ne.symm (below_ne hM (self_succ hM (zero M)))
  rw [u,b.glyphStar]
  simp [Fits,index,nz]

theorem printedRaw (s : b.ops.stock p) (c : b.ops.floor p = Tape.count P) :
    Boundary.Raw (b.print d 0 P p) :=
  Boundary.rawTable (b.rawLine d s c)

end Arithmetic.Board
#print axioms Arithmetic.Board.typed
#print axioms Arithmetic.Board.printedRaw

end IHMS2.Internal.Chart
