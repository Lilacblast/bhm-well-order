import IHMS2Z2.BM4ChartConeNotes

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

theorem sameRoot (d : 0 < w) (g : b.Geom h P) :
    Same (b.print d h (tape P) (idOf P)) (b.value d P) := by
  intro i
  rw [value,print,print,Tape.size,Tape.size,b.lineLen,b.lineLen]
  refine ⟨Iff.rfl,fun u => ?_⟩
  rw [Tape.look,Tape.look,b.lineItem,b.lineItem,b.rootRead d h _ i g.2 u]

theorem pageRoot (d : 0 < w) (g : b.Geom h P) : Same (b.page d h P) (b.value d P) := by
  have r := b.printedRaw d (b.siteStock _ _ g.2) g.1.2
  have s : Raw (b.print d h (tape P) (idOf P)) := by
    intro k l
    have y := b.sameRoot d g k
    rw [y.2 l]
    exact r _ (y.1.mp l)
  exact (rawNote s).trans (b.sameRoot d g)

theorem focusPage (d : 0 < w) (P : Obj hM X) (h) :
    b.page d h (b.focus P (b.O.root (idOf P))) = b.page d h P := by
  rw [focusSelf,page,tape_site,idOf_site]
  rfl

theorem windowRoot (d : 0 < w) (p : b.Usable P) (q : b.Geom h Q)
    (v : b.Chosen h P Q A) :
    Same (cut w h A (b.value d Q)) (b.page d h P) := by
  have r : b.Projects h P Q := by
    obtain ⟨k,t,f,_⟩ := v
    exact ⟨k,t,f⟩
  have m : b.OnSite h P (b.O.root (idOf Q)) :=
    (b.onProjects r _).mpr (b.geoActive _ _ q.2)
  have e := b.restoreAt d p (b.usable q) v m
  obtain ⟨k,t,f⟩ := r
  have c := (b.measureLink _ _ _ _ f).2.2.1
  rw [b.focusPage,←c,b.focusPage] at e
  exact ((b.pageRoot d q).symm.clipBoth _ (hitTest w h A)).trans e

theorem pageLt (d : 0 < w) (g : b.Geom h P) (x : Num M) :
    (Ω).Lt (b.page d h (b.focus P x)) (b.value d P) ↔
      b.strict d h (b.O.point (idOf P) x) (idOf (M:=M) P) := by
  have s := b.usable g
  have u := b.printLE d (Tape.Prefix.self (tape P)) (Tape.Prefix.self (tape P))
    g.1.1 (b.typed d h s.2 g.1.2)
    (b.typed d h (b.pointStock _ x s.2) (by rw [b.focusFloor]; exact g.1.2))
  have r := b.sameRoot d g
  have a : Raw (b.value d P) := b.printedRaw d s.2 g.1.2
  let Z := b.print d h (tape P) (b.O.point (idOf P) x)
  have v : (Ω).le (b.value d P) Z ↔ ¬b.strict d h (b.O.point (idOf P) x) (idOf (M:=M) P) :=
    ⟨fun l => u.mp ((Ω).tr (r.le _) l),fun l => (Ω).tr (r.symm.le _) (u.mpr l)⟩
  rw [Scale.Lt,page,b.tape_focus,b.id_focus,←(separateNote a Z).2,v,Classical.not_not]

end Arithmetic.Board
#print axioms Arithmetic.Board.pageRoot
#print axioms Arithmetic.Board.windowRoot
#print axioms Arithmetic.Board.pageLt

end IHMS2.Internal.Chart
