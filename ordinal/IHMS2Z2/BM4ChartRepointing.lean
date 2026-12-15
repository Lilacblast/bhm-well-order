import IHMS2Z2.BM4ChartRootComparison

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


@[simp] theorem id_focus (P : Obj hM X) (x : Num M) :
    idOf (b.focus P x) = b.O.point (idOf P) x := by rw [focus,idOf_site]
@[simp] theorem tape_focus (P : Obj hM X) (x : Num M) :
    tape (b.focus P x) = tape P := by rw [focus,tape_site]

@[simp] theorem focusRoot (p x) : b.O.root (b.O.point p x) = x := b.sndJoin _ _
@[simp] theorem focusFloor (p x) : b.O.floor (b.O.point p x) = b.O.floor p := by
  unfold Ops.floor Ops.point
  rw [b.fstJoin]
@[simp] theorem focusLayout (p x) : b.O.layout (b.O.point p x) = b.O.layout p := by
  unfold Ops.layout Ops.point
  rw [b.fstJoin]
@[simp] theorem focusCell (p x j y) : b.O.cell (b.O.point p x) j y = b.O.cell p j y := by
  unfold Ops.cell Ops.data Ops.point
  rw [b.fstJoin]

theorem atTape (t : b.HasTape P) (x) : b.HasTape (b.focus P x) := by
  simp only [HasTape,tape_focus,id_focus,focusFloor]
  exact t

theorem atOrigin (t : b.Origin P) (l : below x (b.O.width (idOf P))) :
    b.Origin (b.focus P x) := by
  refine ⟨b.atTape t.1 _,?_⟩
  rw [id_focus]
  exact b.closed _ ⟨0,Nat.zero_le _,.inl (.inr (.inl ⟨_,x,t.2,l,rfl⟩))⟩

def Prepared (h : Nat) (P : Obj hM X) :=
  b.HasTape P ∧ b.ok (b.O.ready h (idOf P))

theorem originBegin (t : b.Origin P) : b.Begin P :=
  ⟨t.1,b.closed _ ⟨0,Nat.zero_le _,.inl (.inr (.inr (.inl ⟨_,t.2,rfl⟩)))⟩⟩

theorem originReady (t : b.Origin P) (l : 0 < h) (m : h < w) : b.Prepared h P :=
  ⟨t.1,b.closed _ ⟨h,Nat.le_of_lt m,.inl (.inr (.inr (.inr ⟨_,t.2,l,m,rfl⟩)))⟩⟩

theorem beginAt (t : b.Geom h P) (l : h ≤ w) (m : b.OnSite 1 P x) :
    b.Begin (b.focus P x) := by
  refine ⟨b.atTape t.1 _,?_⟩
  rw [id_focus]
  exact b.closed _ ⟨h,l,.inr (.inl (.inl ⟨_,_,t.2,m,rfl⟩))⟩

theorem demote (t : b.Geom (h+1) P) (l : 0 < h) (m : h ≤ w) :
    b.Geom h P ∧ b.Prepared h P := by
  exact ⟨⟨t.1,b.closed _ ⟨h,m,.inr (.inl (.inr (.inl ⟨_,t.2,l,.inl rfl⟩)))⟩⟩,
    ⟨t.1,b.closed _ ⟨h,m,.inr (.inl (.inr (.inl ⟨_,t.2,l,.inr rfl⟩)))⟩⟩⟩

end Arithmetic.Board
#print axioms Arithmetic.Board.atOrigin
#print axioms Arithmetic.Board.originReady
#print axioms Arithmetic.Board.demote

end IHMS2.Internal.Chart
