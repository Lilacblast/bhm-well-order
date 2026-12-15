import IHMS2Z2.BM4ChartStarPositions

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
theorem cutHit (d : 0 < w) (h) (t : Tape.Cut Q k A) (s : b.ops.stock q)
    (c : b.ops.floor q = Tape.count Q) (i : Num M) :
    Hit w h A i (item (wash (b.print d h Q q)) i) ↔
      b.ops.crosses w h k i (b.stream d h q i) := by
  have e : b.ops.lit 0 ≠ b.ops.lit 1 := below_ne (M:=M) hM (self_succ hM (zero M))
  have f : b.ops.lit 2 ≠ b.ops.lit 1 :=
    Ne.symm (below_ne (M:=M) hM (self_succ hM (succ (zero M))))
  have v : b.ops.lit 2 ≠ b.ops.lit 0 := Ne.symm (below_ne (M:=M) hM
    (below_trans hM (self_succ hM (zero M)) (self_succ hM _)))
  rw [washItem,print,Tape.look,b.lineItem,Ops.crosses]
  rcases b.readOld d h q s i with ⟨r,n,l,u⟩|⟨n,u⟩|⟨_,n,u⟩
  · rw [u,b.glyphTag,ticketRender,washMark,markHit]
    have m : Before (left (Tape.slot Q r)) A ↔ b.ops.lt r k := t r (c ▸ l)
    simp only [Ops.category,Ops.index,Ops.sym,b.fstJoin,b.sndJoin,e,m,
      false_or,true_and]
    exact and_congr (b.underRow h i).symm Iff.rfl
  · rw [u,b.glyphNumber,numRender,washNum]
    exact iff_of_false (numSafe _ _ _ _ _) (by simp only [Ops.category,Ops.sym,b.fstJoin,
      v,f,false_and,or_self,not_false_eq_true])
  rw [u,b.washedStar]
  exact iff_of_true (stopHit ..) (.inl (by rw [Ops.category,Ops.sym,b.fstJoin]))

theorem echoPrinted (d : 0 < w) (h) (r : b.ops.echoes w h (b.stream d h) p q k)
    (l : b.ops.length w p = b.ops.length w q)
    (g : b.ops.stock p) (s : b.ops.stock q)
    (v : b.ops.floor p = Tape.count P) (c : b.ops.floor q = Tape.count Q)
    (e : Tape.Prefix P Q) (t : Tape.Cut Q k A) :
    Same (cut w h A (note (b.print d h Q q))) (note (b.print d h P p)) := by
  apply echoNote
  · rw [print,print,Tape.size,Tape.size,b.lineLen,b.lineLen,l]
  intro i u
  have y := u.1
  rw [washLen,print,Tape.size,b.lineLen] at y
  have z := r i y (fun j b' a => u.2 _ b' ((b.shortHit d h P g j).mpr a))
  rw [b.shortHit d h P g,b.cutHit d h t s c]
  rcases z with ⟨f,m,a⟩|⟨f,m⟩
  · refine ⟨iff_of_false f m,fun _ => ?_⟩
    have o := b.typed d h g v i (by rw [b.lineLen]; exact y)
    rw [b.lineItem] at o
    rw [washItem,washItem,print,print,Tape.look,Tape.look,b.lineItem,b.lineItem,
      ←a,Letter.keep e o]
  exact ⟨iff_of_true f m,fun g => (g f).elim⟩

end Arithmetic.Board
#print axioms Arithmetic.Board.cutHit
#print axioms Arithmetic.Board.echoPrinted

end IHMS2.Internal.Chart
