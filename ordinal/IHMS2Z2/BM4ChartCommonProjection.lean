import IHMS2Z2.BM4ChartFixedFamily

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

/-- Keep the agreed rank of the cut through every promotion. -/
def Chosen (h : Nat) (P Q A : Obj hM X) :=
  ∃ i, Tape.Extends (tape P) (tape Q) i ∧
    b.ok (b.O.track h (idOf P) (idOf Q) i) ∧ Tape.key (tape Q) i = A

theorem chooseStart (d : 0 < w) (v : b.Begin P) (a : Rank A)
    (l : Before (Tape.bound (tape P)) A) :
    ∃ Q, (b.registry d).Level 0 Q ∧ b.Chosen 1 P Q A := by
  obtain ⟨B,r,z⟩ := Stamp.beyondOne a
  let S := couple A A
  have e : left S = A := left_couple ..
  obtain ⟨q,u,g,_⟩ := b.firstLift v (A := S) (by rw [e]; exact l) (by rw [e]; exact z) r d
  refine ⟨_,g,b.O.floor (idOf P),?_,?_,?_⟩
  · rw [tape_site,v.1.2]
    exact Tape.added _ _ _
  · rw [idOf_site]
    exact b.closed _ ⟨0,Nat.zero_le _,.inr (.inr (.inr (.inl (.inl ⟨_,q,v.2,u,.inr rfl⟩))))⟩
  rw [Tape.key,tape_site,v.1.2,Tape.pushed,e]

theorem chooseRaise (l : h+1 ≤ w) (v : b.Available d h P) (e : b.Chosen (h+1) P Q A)
    (q : (b.registry d).Level h Q) :
    ∃ R, (b.registry d).Level (h+1) R ∧ b.Chosen (h+2) P R A := by
  have t : b.Geom (h+1) Q := q.1
  obtain ⟨s,a,_,r,c,y,z⟩ := Stamp.single t.1.1.1 (b.familyWell d t)
  obtain ⟨j,g,u,k⟩ := e
  obtain ⟨i,_,n,b',p,o⟩ := b.paidRaise l (b.availablePass v l t ⟨j,g,u⟩) q y c r z
  exact ⟨_,n,j,g.later p.1,b.closed _ ⟨h+1,l,.inr (.inr (.inr (.inr (.inr (.inl (⟨_,_,_,j,b',v.1.2,u,o,rfl⟩))))))⟩,
    (g.keep p.1).trans k⟩

theorem projectAt (l : h+1 ≤ w) (t : (b.registry d).Level h P) (m : b.OnSite (h+1) P x)
    (a : Rank A) (v : Before (Tape.bound (tape P)) A) :
    ∃ Q, (b.registry d).Level h Q ∧ b.Chosen (h+1) (b.focus P x) Q A := by
  induction h with
  | zero => exact b.chooseStart d (b.beginAt t.1 l m) a (by rw [tape_focus]; exact v)
  | succ h ih =>
    have e := Nat.le_of_succ_le l
    obtain ⟨u,g⟩ := b.availableLevel t e
    obtain ⟨Q,q,k⟩ := ih e u (b.lowerActive _ _ _ m)
    exact b.chooseRaise e (b.availableAt g e m) k q

end Arithmetic.Board
#print axioms Arithmetic.Board.chooseStart
#print axioms Arithmetic.Board.chooseRaise
#print axioms Arithmetic.Board.projectAt

end IHMS2.Internal.Chart
