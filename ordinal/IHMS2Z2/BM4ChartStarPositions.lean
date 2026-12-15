import IHMS2Z2.BM4ChartVisibleEcho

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

variable {h u : Nat} {D E Y Z : Obj hM X}


variable {d : 0 < w}

open Boundary
theorem underRow (h) (k : Num M) : b.O.under w h k ↔ RowBelow w h k := by
  induction h with
  | zero =>
    exact ⟨fun ⟨j,_,l,_⟩ => False.elim (DiagramColumns.below_zero hM j l),fun l => False.elim l⟩
  | succ h ih =>
    rw [RowBelow,←ih]
    constructor
    · rintro ⟨j,i,t,r⟩
      rcases (DiagramColumns.below_succ hM j (b.O.lit h)).mp t with l|e
      · exact .inl ⟨j,i,l,r⟩
      exact .inr ⟨i,by rw [r,e,b.addrPos]⟩
    rintro (⟨j,i,t,r⟩|⟨i,t⟩)
    · exact ⟨j,i,(DiagramColumns.below_succ hM j (b.O.lit h)).mpr (.inl t),r⟩
    exact ⟨b.O.lit h,i,self_succ hM (b.O.lit h),by rw [b.addrPos,t]⟩

theorem washedStar (P : Obj hM X) (n : Num M) :
    normalizeStar (render P (b.glyph (b.ops.sym 1 (b.ops.lit 0) n))) = stop hM X := by
  rw [normalizeStar,render,kind_field,b.glyphStar,kind_field,if_pos rfl]

theorem shortHit (d : 0 < w) (h) (P : Obj hM X) (s : b.ops.stock p) (i : Num M) :
    Hit 0 0 (stop hM X) i (item (wash (b.print d h P p)) i) ↔
      b.ops.category (b.stream d h p i) = b.ops.lit 1 := by
  have e : b.ops.lit 0 ≠ b.ops.lit 1 := below_ne (M:=M) hM (self_succ hM (zero M))
  have f : b.ops.lit 2 ≠ b.ops.lit 1 := Ne.symm (below_ne (M:=M) hM (self_succ hM (succ (zero M))))
  rw [washItem,print,Tape.look,b.lineItem]
  rcases b.readOld d h p s i with ⟨r,t,_,u⟩|⟨n,u⟩|⟨_,n,u⟩
  · rw [u,b.glyphTag,ticketRender,washMark,markHit,Ops.category,Ops.sym,b.fstJoin]
    exact iff_of_false (fun r => r.1) e
  · rw [u,b.glyphNumber,numRender,washNum,Ops.category,Ops.sym,b.fstJoin]
    exact iff_of_false (numSafe _ _ _ _ _) f
  rw [u,b.washedStar,Ops.category,Ops.sym,b.fstJoin]
  exact iff_of_true (stopHit ..) rfl

end Arithmetic.Board
#print axioms Arithmetic.Board.underRow
#print axioms Arithmetic.Board.shortHit

end IHMS2.Internal.Chart
