import IHMS2Z2.BM4ChartLabelMotion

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
local notation "Ω" => lex (order hM X)

variable {a : Obj hM X}


def Classified (d : 0 < w) (h : Nat) (P : Obj hM X) :=
  b.O.classified w h b.ok (b.stream d 0) (idOf P)

def BaseNum (h : Nat) (P : Obj hM X) :=
  b.O.plain (idOf P) (b.O.lit h) (b.O.root (idOf P))

theorem returnTag (a : b.BaseNum (h+1) P) (s : b.ReturnStep d h P Q) :
    (b.shade d (h+1)).tag P = (b.shade d (h+1)).tag Q := by
  obtain ⟨g,x,v,q,t⟩ := s
  change b.Projects (h+1) (b.focus P x) Q at t
  obtain ⟨n,p,t⟩ := t
  rw [b.tape_focus] at p
  rw [b.id_focus] at t
  exact (b.tagSame d (h:=h+1) g.1 q.1 p.1).mpr
    (b.returnSame d (h+1) _ _ _ n g.1.2 q.1.2 t a v.1)

theorem shallow (g : (b.registry d).Level h P) (a : b.BaseNum (h+1) P)
    (r : b.Classified d (h+1) P) (u : b.IsExit (h+1) P x)
    (l : ¬b.O.rises (idOf P) (h+1) (b.O.root (idOf P)) x)
    (v : (b.registry d).Draw h (b.focus P x) Q) :
    b.ReturnStep d h P Q ∨ (b.shade d (h+1)).lt ((b.shade d (h+1)).tag Q) ((b.shade d (h+1)).tag P) := by
  have t : b.Projects (h+1) (b.focus P x) Q := v.2
  obtain ⟨n,p,t⟩ := t
  rw [b.tape_focus] at p
  rw [b.id_focus] at t
  rcases r g.1.2 a x _ n u l v.1.1.2 t with f|z
  · exact Or.inl ⟨g,x,f,v⟩
  exact Or.inr (b.tagBefore d (h:=h+1) g.1 v.1.1 p.1 z)

theorem actualBase (u : b.Actual d h P) : b.BaseNum (h+1) P :=
  b.actualPlain u (b.geoActive (h+1) _ u.1.1.2)

theorem actualClass (u : b.Actual d h P) : b.Classified d (h+1) P := by
  obtain ⟨_,p,g,n,_,t⟩ := u
  exact b.sourceClass d (h+1) _ _ n g.2 t

theorem actualRange (u : b.Actual d h P) : b.RangeOK d (h+1) (idOf P) := by
  obtain ⟨_,p,g,n,_,t⟩ := u
  exact b.sourceRange d (h+1) _ _ n g.2 t

end Arithmetic.Board
#print axioms Arithmetic.Board.returnTag
#print axioms Arithmetic.Board.shallow
#print axioms Arithmetic.Board.actualBase
#print axioms Arithmetic.Board.actualClass
#print axioms Arithmetic.Board.actualRange

end IHMS2.Internal.Chart
