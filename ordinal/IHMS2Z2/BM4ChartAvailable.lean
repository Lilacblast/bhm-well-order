import IHMS2Z2.BM4ChartPositionTransfer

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

theorem availableOrigin (t : b.Origin P) (l : h+1 < w) (d : 0 < w) : b.Available d h P := by
  refine ⟨b.originReady t (Nat.zero_lt_succ _) l,?_⟩
  intro c u
  change b.Old (h+1) P c at u
  obtain ⟨x,i,_,_,f,_⟩ := u
  have z : succ i = zero M := f.symm.trans (b.originalPlain _ t.2 (b.O.lit (h+1)) x)
  exact False.elim (DiagramColumns.below_zero hM i (z ▸ self_succ hM i))

theorem availableLevel (t : (b.registry d).Level (h+1) P) (l : h+1 ≤ w) :
    (b.registry d).Level h P ∧ b.Available d h P := by
  obtain ⟨v,u⟩ := ((b.registry d).levelRule _ _).mp t
  obtain ⟨i,a⟩ := b.demote v (Nat.zero_lt_succ _) l
  exact ⟨((b.registry d).levelRule _ _).mpr ⟨i,fun j m => u j (Nat.lt_succ_of_lt m)⟩,
    a,u h (Nat.lt_succ_self _)⟩

theorem availableAt (t : b.Available d h P) (l : h+1 ≤ w) (g : b.OnSite (h+2) P x) :
    b.Available d h (b.focus P x) := by
  refine ⟨b.readyAt t.1 l g,?_⟩
  intro c u
  change b.Old (h+1) (b.focus P x) c at u
  obtain ⟨y,i,q,e,f,r,a⟩ := u
  unfold IsExit at e
  rw [id_focus] at e r
  rw [tape_focus] at a
  unfold Ops.flag at f
  rw [id_focus,focusCell] at f
  have v : b.O.point (b.O.point (idOf P) x) y = b.O.point (idOf P) y :=
    congrArg (fun z => b.O.join z y) (b.fstJoin _ _)
  rw [v] at r
  exact t.2 c ⟨y,i,q,b.pullExit _ _ _ _ g e,f,r,a⟩

theorem availablePass (t : b.Available d h P) (l : h+1 ≤ w) (g : b.Geom (h+1) Q)
    (v : b.Projects (h+1) P Q) : b.Available d h Q := by
  refine ⟨b.readyPass t.1 l g v,?_⟩
  intro c u R j
  change b.Old (h+1) Q c at u
  obtain ⟨x,i,q,e,f,r,rfl⟩ := u
  rw [right_couple] at j
  rw [left_couple]
  obtain ⟨a,y,z⟩ := v
  obtain ⟨s,k,i₁⟩ := b.trackedExit _ _ _ _ _ z e
  have old : below i (Tape.count (tape P)) := by
    rw [← t.1.1.2]
    exact b.readyStock _ _ t.1.2 (b.O.lit (h+1)) x i (i₁.trans f)
  rw [y.1.2 i old]
  exact b.oldBook t.2 s (i₁.trans f) j.1
    (fun _ d' => b.through l ⟨a,y,z⟩ k d' (b.focusBare r) j.2)

end Arithmetic.Board
#print axioms Arithmetic.Board.availableOrigin
#print axioms Arithmetic.Board.availableLevel
#print axioms Arithmetic.Board.availableAt
#print axioms Arithmetic.Board.availablePass

end IHMS2.Internal.Chart
