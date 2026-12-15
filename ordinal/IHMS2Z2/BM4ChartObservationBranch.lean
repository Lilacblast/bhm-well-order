import IHMS2Z2.BM4ChartEntryDecomposition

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

theorem projectsChosen (v : b.Projects h P Q) : ∃ A, b.Chosen h P Q A := by
  obtain ⟨k,t,r⟩ := v
  exact ⟨_,k,t,r,rfl⟩

theorem projRoot (v : b.Projects h (b.focus P x) Q) :
    b.O.root (idOf Q) = x := by
  obtain ⟨k,_,r⟩ := v
  rw [←(b.measureLink _ _ _ k r).2.2.1,b.id_focus,b.focusRoot]

theorem branchVisit (a : b.Entry h P x) (v : b.Projects h (b.focus P x) Q) :
    b.Visit h Q y ↔ b.Visit h P y ∧ b.Prior h P y x := by
  obtain ⟨k,_,r⟩ := v
  unfold Visit Prior
  rw [←b.visitMoves _ _ _ _ _ r,b.id_focus]
  exact b.visitInside _ _ _ _ a.1

theorem branchPrior (a : b.Entry h P x) (v : b.Projects h (b.focus P x) Q)
    (u : b.Visit h Q y) :
    b.Prior h P y z ↔ z = x ∨ b.Prior h Q y z := by
  have f := (b.onProjects v y).mpr u.2.1
  obtain ⟨k,_,r⟩ := v
  have l := (b.visitMoves _ _ _ _ y r).mpr u
  unfold Prior
  rw [←b.priorMoves h _ _ k _ _ r f,b.id_focus]
  rw [b.id_focus] at l
  exact b.priorInside _ _ _ _ _ a l

theorem branchPortion (a : b.Entry h P x) (v : b.Projects h (b.focus P x) Q)
    (u : b.Visit h Q y) :
    b.Portion h P y z ↔ z = b.O.root (idOf P) ∨ b.Portion h Q y z := by
  rw [Portion,Portion,b.projRoot v,b.branchPrior a v u]
  exact or_congr Iff.rfl (or_left_comm)

theorem branchChoice (u : b.Visit h P y) :
    ∃ x, b.Entry h P x ∧ (y = x ∨ b.Prior h P y x) :=
  b.hasEntry h _ _ u

theorem firstPortion (a : b.Entry h P x) :
    b.Portion h P x z ↔ z = b.O.root (idOf P) ∨ z = x :=
  or_congr Iff.rfl (or_iff_left (a.2 z))

theorem branchCut (d : 0 < w) (p : b.Geom h P) (q : b.Geom h Q)
    (v : b.Chosen h (b.focus P x) Q A) (u : b.OnSite h Q z) :
    Same (cut w h A (b.atCol d h Q z)) (b.atCol d h P z) := by
  have s : b.Projects h (b.focus P x) Q := by
    obtain ⟨k,t,r,_⟩ := v
    exact ⟨k,t,r⟩
  have f := b.restoreAt d (b.useAt (b.usable p) x) (b.usable q) v
    ((b.onProjects s z).mpr u)
  rw [b.refocus] at f
  exact f

end Arithmetic.Board
#print axioms Arithmetic.Board.branchVisit
#print axioms Arithmetic.Board.branchPrior
#print axioms Arithmetic.Board.branchPortion
#print axioms Arithmetic.Board.branchChoice
#print axioms Arithmetic.Board.branchCut

end IHMS2.Internal.Chart
