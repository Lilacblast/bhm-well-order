import IHMS2Z2.BM4ChartFirstTape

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

def Actual (h : Nat) (Q : Obj hM X) :=
  (b.registry d).Level h Q ∧ ∃ P, b.Origin P ∧ b.Projects (h+1) P Q

abbrev firstNum : Num M → Num M → Prop := b.First

def Root (P : Obj hM X) (i : Num M) (Q : Obj hM X) :=
  b.firstNum i (idOf Q) ∧ tape Q = P

theorem actualDef (h : Nat) : Query (b.Actual d h) := by
  intro _ _
  unfold Actual
  repeat' first | apply (b.registry d).levelDef | apply b.originDef | apply b.projectDef | pair_rule

theorem rootDef (P : Obj hM X) : Invariant (b.Root P) := by
  intro _ _ _ _
  unfold Root
  apply Scheme.and
  · unfold idOf
    apply Rel2.form (s := b.firstNum) b.firstLaw <;> repeat' pair_rule
  unfold tape
  repeat' pair_rule

theorem rootOrigin (g : Tape.Good P) (l : Tape.count P = succ (zero M))
    (a : b.Root P i Q) (t : b.O.floor (idOf Q) = succ (zero M)) :
    b.Actual d 0 Q := by
  have gg : b.HasTape Q := by rw [HasTape,a.2,t,l];exact ⟨g,rfl⟩
  refine ⟨⟨⟨gg,b.firstGeo a.1⟩,trivial⟩,?_⟩
  obtain ⟨⟨p,u,v⟩,y⟩ := a
  have s : b.ok (b.O.source p) := b.closed _
    ⟨0,Nat.zero_le _,.inl (.inl ⟨p,⟨i,u⟩,rfl⟩)⟩
  have c : b.ok (b.O.beginAt p) := b.closed _
    ⟨0,Nat.zero_le _,.inl (.inr (.inr (.inl ⟨p,s,rfl⟩)))⟩
  have tr : b.ok (b.O.track 1 p (idOf Q) (b.O.floor p)) := b.closed _
    ⟨0,Nat.zero_le _,.inr (.inr (.inr (.inl (.inl ⟨p,_,c,v,.inr rfl⟩))))⟩
  have pos : below (b.O.floor p) (succ (zero M)) := by
    rw [←t,v.2.1]
    exact self_succ hM _
  have e := ((DiagramColumns.below_succ hM ..).mp pos).resolve_left
    (DiagramColumns.below_zero hM _)
  refine ⟨site p (Tape.emptyWith (Tape.bound P)),?_,?_⟩
  · simp only [Origin,HasTape,tape_site,idOf_site,Tape.emptyCount]
    exact ⟨⟨Tape.emptyGood g.1,e⟩,s⟩
  refine ⟨b.O.floor p,?_,?_⟩
  · rw [tape_site,y,e]
    exact Tape.fromEmpty l _
  rw [idOf_site]
  exact tr

end Arithmetic.Board
#print axioms Arithmetic.Board.actualDef
#print axioms Arithmetic.Board.rootDef
#print axioms Arithmetic.Board.rootOrigin

end IHMS2.Internal.Chart
