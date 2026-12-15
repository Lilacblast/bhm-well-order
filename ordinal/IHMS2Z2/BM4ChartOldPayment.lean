import IHMS2Z2.BM4ChartExitPull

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

theorem focusBare {x q : Num M} (p : b.O.bare h (b.O.point (idOf P) x) q) :
    b.Bare h (b.focus P x) (site q (tape P)) := by
  simp only [Bare,tape_site,tape_focus,id_focus,idOf_site]
  exact ⟨trivial,p⟩

theorem plainFocus (p : b.O.plain (idOf P) (b.O.lit h) x) :
    b.Bare h (b.focus P x) (b.focus P x) := by
  refine ⟨rfl,⟨rfl,rfl,fun _ _ _ => rfl⟩,rfl,?_,fun _ _ => rfl⟩
  unfold Ops.load
  rw [id_focus,focusRoot,focusCell]
  unfold Ops.plain Ops.flag at p
  rw [← p]
  exact (b.joinParts _).symm

theorem oldBook (v : (b.registry d).Paid h P)
    (t : b.IsExit (h+1) P x)
    (f : b.O.flag (idOf P) (b.O.lit (h+1)) x = succ i)
    (e : (b.registry d).Level h R)
    (r : ∀ A, b.Bare (h+1) (b.focus P x) A → b.Projects (h+1) A R) :
    Stamp.Book (b.LE d) ((b.registry d).Family h) (Tape.slot (tape P) i) R := by
  obtain ⟨q,a⟩ := b.bareFocus (h+1) P x
  have g := v (couple (Tape.slot (tape P) i) (site q (tape P))) ⟨x,i,q,t,f,a,rfl⟩ R
  rw [right_couple,left_couple] at g
  exact g ⟨e,r _ (b.focusBare a)⟩

theorem paidBare (m : h+1 ≤ w) (l : u < h)
    (p : b.Bare (h+1) P Q) (v : (b.registry d).Paid u P) :
    (b.registry d).Paid u Q := by
  intro c g R y
  change b.Old (u+1) Q c at g
  obtain ⟨x,i,q,t,f,a,rfl⟩ := g
  rw [right_couple] at y
  rw [left_couple,p.1]
  have ul := Nat.succ_lt_succ l
  have r := b.exitBare ul _ _ _ p.2 t
  have j : b.O.flag (idOf P) (b.O.lit (u+1)) x = succ i := by
    unfold Ops.flag
    rw [p.2.1.2.2 _ _ (b.lit_ne ul)]
    exact f
  exact b.oldBook v r j y.1 (fun _ k =>
    b.undoBare m (Nat.le_of_lt ul) p r.1 k (b.focusBare a) y.2)

theorem geomBare (m : h ≤ w) (p : b.Bare h P Q) (g : b.Geom h P) : b.Geom h Q := by
  refine ⟨?_,b.closed _ ⟨h,m,.inr (.inl (.inr (.inr ⟨_,_,g.2,p.2,rfl⟩)))⟩⟩
  unfold HasTape
  rw [p.1,p.2.2.1]
  exact g.1

theorem levelBare (m : h+1 ≤ w) (p : b.Bare (h+1) P Q) (g : (b.registry d).Level h P) :
    (b.registry d).Level h Q := by
  obtain ⟨t,v⟩ := ((b.registry d).levelRule h P).mp g
  exact ((b.registry d).levelRule h Q).mpr
    ⟨b.geomBare m p t,fun j l => b.paidBare m l p (v j l)⟩

end Arithmetic.Board
#print axioms Arithmetic.Board.oldBook
#print axioms Arithmetic.Board.paidBare
#print axioms Arithmetic.Board.levelBare

end IHMS2.Internal.Chart
