import IHMS2Z2.BM4ChartSiteMeasures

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

theorem exitOn (t : b.Geom h P) (e : b.IsExit h P x) : b.OnSite h P x :=
  ⟨(b.geoActive h _ t.2).1,e.2.2.1,e.2.1⟩

theorem shorter (t : b.Geom h P) (g : b.OnSite h P x)
    (l : below (b.O.root (idOf P)) x) (v : b.Projects h (b.focus P x) Q) :
    below (b.O.mass (idOf Q)) (b.O.mass (idOf P)) ∧
    below (b.O.length w (idOf Q)) (b.O.length w (idOf P)) := by
  obtain ⟨a,_,z⟩ := v
  rw [id_focus] at z
  obtain ⟨i,j,_⟩ := b.measureLink h _ _ _ z
  rw [← i,← j]
  exact b.measureDrop _ _ _ t.2 g l

theorem wellLength (d : 0 < w) (C : Obj hM X → Prop)
    (g : ∀ P, C P → below (b.O.length w (idOf P)) (succ n)) : Inner.Well (b.LE d) C := by
  intro F m v
  obtain ⟨G,e⟩ := tabulate (f := fun i => b.value d (row F i)) (by apply b.valueDef; code_solve)
  apply Word.bound _ (Letter.bounded hM X) n G
  · intro i
    rw [e,value,print,Tape.size,lineLen]
    exact g _ (m i)
  intro i j l
  rw [e,e]
  exact v i j l

theorem fixedWell (d : 0 < w) (h : Nat) (P : Obj hM X) :
    Inner.Well (b.LE d) ((b.registry d).Draw h P) := by
  apply b.wellLength d _ (n := b.O.length w (idOf P))
  rintro Q ⟨_,a,_,u⟩
  rw [(b.measureLink _ _ _ _ u).2.1]
  exact self_succ hM _

theorem familyWell (d : 0 < w) (t : b.Geom (h+1) P) :
    Inner.Well (b.LE d) ((b.registry d).Family h P) := by
  apply b.wellLength d _ (n := b.O.length w (idOf P))
  rintro Q ⟨Y,⟨x,u,rfl⟩,_,p⟩
  exact (DiagramColumns.below_succ hM _ _).mpr
    (.inl (b.shorter t (b.exitOn t u.1) u.1.1 p).2)

theorem advanceOne (l : h+1 ≤ w) (g : b.Available d h P) (u : b.Projects (h+1) P Q)
    (q : (b.registry d).Level h Q) :
    ∃ R, (b.registry d).Level (h+1) R ∧ b.Projects (h+2) P R := by
  have t : b.Geom (h+1) Q := q.1
  obtain ⟨s,a,_,r,c,y,z⟩ := Stamp.single t.1.1.1 (b.familyWell d t)
  obtain ⟨i,_,v,k⟩ := b.paidRaise l (b.availablePass g l t u) q y c r z
  exact ⟨_,v,b.upward l g.1 u k⟩

end Arithmetic.Board
#print axioms Arithmetic.Board.shorter
#print axioms Arithmetic.Board.wellLength
#print axioms Arithmetic.Board.fixedWell
#print axioms Arithmetic.Board.familyWell
#print axioms Arithmetic.Board.advanceOne

end IHMS2.Internal.Chart
