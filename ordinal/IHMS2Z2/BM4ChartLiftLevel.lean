import IHMS2Z2.BM4ChartPaymentLift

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

theorem raisedTape (t : b.HasTape P) (l : b.O.lift h (idOf P) q)
    (a : Before (Tape.bound (tape P)) (left A)) (z : Before (left A) B) (r : Rank B) :
    b.HasTape (site q (Tape.push (tape P) A B)) := by
  unfold HasTape
  rw [tape_site,idOf_site,Tape.count_push,← t.2]
  exact ⟨t.1.push a z r,l.2.1⟩

theorem firstLift (t : b.Begin P) (a : Before (Tape.bound (tape P)) (left A))
    (z : Before (left A) B) (r : Rank B) (d : 0 < w) :
    ∃ q, b.O.lift 0 (idOf P) q ∧
      let Q := site q (Tape.push (tape P) A B)
      (b.registry d).Level 0 Q ∧ b.Projects 1 P Q := by
  obtain ⟨q,u⟩ := b.raiseOn 0 _ (b.beginActive _ t.2)
  refine ⟨q,u,?_,?_⟩
  · apply ((b.registry d).levelRule _ _).mpr
    refine ⟨⟨b.raisedTape t.1 u a z r,?_⟩,fun _ e => False.elim (Nat.not_lt_zero _ e)⟩
    rw [idOf_site]
    exact b.closed _ ⟨0,Nat.zero_le _,.inr (.inr (.inr (.inl (.inl ⟨_,q,t.2,u,.inl rfl⟩))))⟩
  refine ⟨b.O.floor (idOf P),?_,?_⟩
  · rw [tape_site,t.1.2]
    exact Tape.added _ _ _
  rw [idOf_site]
  exact b.closed _ ⟨0,Nat.zero_le _,.inr (.inr (.inr (.inl (.inl ⟨_,q,t.2,u,.inr rfl⟩))))⟩

theorem paidRaise (m : h+1 ≤ w) (t : b.Available d h P)
    (g : (b.registry d).Level h P)
    (a : Before (Tape.bound (tape P)) (left A)) (z : Before (left A) B) (r : Rank B)
    (v : Stamp.Pays (b.LE d) ((b.registry d).Family h) P A) :
    ∃ q, b.O.lift (h+1) (idOf P) q ∧
      let Q := site q (Tape.push (tape P) A B)
      (b.registry d).Level (h+1) Q ∧ b.Projects (h+2) P Q := by
  have u : b.Geom (h+1) P := g.1
  obtain ⟨q,l⟩ := b.raiseOn _ _ (b.readyActive _ _ t.1.2)
  refine ⟨q,l,?_,?_⟩
  · apply b.advanceLevel m _ g t.2 v
    · refine ⟨b.raisedTape u.1 l a z r,?_⟩
      rw [idOf_site]
      exact b.closed _ ⟨h+1,m,.inr (.inr (.inr (.inl (.inr ⟨_,q,u.2,t.1.2,l,.inl rfl⟩))))⟩
    exact ⟨u,t.1,by rw [idOf_site]; exact l,by rw [tape_site]; exact Tape.prefix_push _ _ _,
      by rw [tape_site,Tape.pushed]⟩
  refine ⟨b.O.floor (idOf P),?_,?_⟩
  · rw [tape_site,u.1.2]
    exact Tape.added _ _ _
  rw [idOf_site]
  exact b.closed _ ⟨h+1,m,.inr (.inr (.inr (.inl (.inr ⟨_,q,u.2,t.1.2,l,.inr rfl⟩))))⟩

end Arithmetic.Board
#print axioms Arithmetic.Board.firstLift
#print axioms Arithmetic.Board.paidRaise

end IHMS2.Internal.Chart
