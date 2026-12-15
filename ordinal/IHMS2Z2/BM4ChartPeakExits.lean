import IHMS2Z2.BM4ChartHighSites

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


open Inner.View (Local)
variable {F G : Obj hM X}


theorem atUnit (l : h+1 ≤ w) (a : b.One (h+1) A x) (g : b.Geom (h+1) P)
    (s : b.Projects (h+1) (b.focus A x) P) (v : b.NewAt (h+1) P y)
    (u : (b.registry d).Draw h (b.focus P y) Q) :
    (b.registry d).Draw h (b.focus A y) Q ∧
      (b.One (h+1) A y ∨ b.NewAt (h+1) A y) := by
  have r := b.projRoot s
  have act : b.OnSite (h+1) (b.focus A x) x := by
    apply (b.onProjects s _).mpr
    have z := b.geoActive (h+1) _ g.2
    rw [r] at z
    exact z
  have c := b.cellProjects (Nat.le_refl _) s act
  obtain ⟨n,ext,t⟩ := s
  obtain ⟨e,j,f⟩ := b.trackedExit _ _ _ n y t v.1
  have pt : b.Projects (h+1) (b.focus A x) P := by
    exact ⟨n,ext,t⟩
  have k := b.across (x:=y) l pt j u.2
  rw [b.refocus] at k
  refine ⟨⟨u.1,k⟩,?_⟩
  have u' := b.cellProjects (h:=h+1) (u:=h+1) (x:=y) (Nat.le_refl _) pt j
  rw [b.id_focus,b.focusCell] at c u'
  rw [b.id_focus] at e
  by_cases z : b.O.rises (idOf A) (h+1) (b.O.root (idOf A)) y
  · refine Or.inl (b.unitRepeat _ _ _ _ a e z ?_)
    intro h'
    apply v.2.2
    rw [Ops.rises,r,←c,←u']
    exact h'
  · refine Or.inr ⟨b.unitExit _ _ _ _ a e,?_,z⟩
    rw [Ops.plain,Ops.flag,u']
    exact v.2.1

theorem peakExits (l : h+1 ≤ w) (m : Local (b.Available d h) F)
    (a : b.Peak d h F P) (v : (b.registry d).Family h P Q) :
    b.ReturnStep d h P Q ∨
      (b.Peak d h F Q ∧ (b.shade d (h+1)).lt ((b.shade d (h+1)).tag Q) ((b.shade d (h+1)).tag P)) ∨
      ∃ i y, b.NewAt (h+1) (row F i) y ∧ (b.registry d).Draw h (b.focus (row F i) y) Q := by
  have p := b.baseOfReady (b.peakAvailable l m a).1
  have r := (b.peakRange m a).2
  obtain ⟨i,x,w,g,s⟩ := a
  obtain ⟨Y,⟨y,f,rfl⟩,u⟩ := v
  obtain ⟨t,j|j⟩ := b.atUnit l w g.1 s f u
  · exact (b.shallow g p r f.1 f.2.2 u).imp_right fun z => Or.inl ⟨⟨i,y,j,t⟩,z⟩
  exact Or.inr (Or.inr ⟨i,y,j,t⟩)

end Arithmetic.Board
#print axioms Arithmetic.Board.atUnit
#print axioms Arithmetic.Board.peakExits

end IHMS2.Internal.Chart
