import IHMS2Z2.BM4ChartOldPayment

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

structure Advance (h : Nat) (P Q s : Obj hM X) : Prop where
  geom : b.Geom h P
  ready : b.Prepared h P
  lift : b.O.lift h (idOf P) (idOf Q)
  pre : Tape.Prefix (tape P) (tape Q)
  fresh : Tape.slot (tape Q) (Tape.count (tape P)) = s

theorem paidLift (m : h+1 ≤ w) (l : u ≤ h) (t : b.Advance (h+1) P Q A)
    (v : (b.registry d).Paid u P)
    (z : u = h → Stamp.Pays (b.LE d) ((b.registry d).Family u) P A) :
    (b.registry d).Paid u Q := by
  intro c g R y
  change b.Old (u+1) Q c at g
  obtain ⟨x,i,q,e,f,a,rfl⟩ := g
  rw [right_couple] at y
  rw [left_couple]
  have ul := Nat.succ_le_succ l
  have r := b.exitLift ul _ _ _ t.lift e
  have back : ∀ B, b.Bare (u+1) (b.focus P x) B →
      ¬ b.O.rises (idOf P) (u+1) (b.O.root (idOf P)) x → b.Projects (u+1) B R :=
    fun _ k n => b.undoLift m ul t.geom t.ready t.lift t.pre r.1 n k (b.focusBare a) y.2
  have split :
      b.O.flag (idOf P) (b.O.lit (u+1)) x = succ i ∨
      (u = h ∧ b.O.plain (idOf P) (b.O.lit (u+1)) x ∧
        ¬ b.O.rises (idOf P) (u+1) (b.O.root (idOf P)) x ∧ b.O.floor (idOf P) = i) := by
    rcases Nat.lt_or_eq_of_le l with l'|rfl
    · left
      unfold Ops.flag
      rw [t.lift.1.2.2 _ _ (b.lit_ne (Nat.succ_lt_succ l'))]
      exact f
    exact (b.flagged _ _ _ x i t.lift r f).imp_right (fun g => ⟨rfl,g⟩)
  rcases split with j|⟨eq,j,n,k⟩
  · have inside : below i (Tape.count (tape P)) := by
      rw [← t.geom.1.2]
      exact b.siteStock _ _ t.geom.2 (b.O.lit (u+1)) x i j
    rw [t.pre.2 i inside]
    have n : ¬ b.O.rises (idOf P) (u+1) (b.O.root (idOf P)) x := by
      intro g
      have r₀ : succ i = zero M := j.symm.trans g.1
      exact DiagramColumns.below_zero hM i (r₀ ▸ self_succ hM i)
    exact b.oldBook v r j y.1 (fun _ k => back _ k n)
  rw [← k,t.geom.1.2,t.fresh]
  exact z eq R ⟨b.focus P x,⟨x,⟨r,j,n⟩,rfl⟩,y.1,back _ (b.plainFocus j) n⟩

def Available (d : 0 < w) (h : Nat) (P : Obj hM X) :=
  b.Prepared (h+1) P ∧ (b.registry d).Paid h P

theorem advanceLevel (m : h+1 ≤ w) (t : b.Advance (h+1) P Q A)
    (g : (b.registry d).Level h P) (k : (b.registry d).Paid h P)
    (z : Stamp.Pays (b.LE d) ((b.registry d).Family h) P A)
    (e : b.Geom (h+2) Q) : (b.registry d).Level (h+1) Q := by
  apply ((b.registry d).levelRule _ _).mpr
  refine ⟨e,fun j l => ?_⟩
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with v|rfl
  · exact b.paidLift m (Nat.le_of_lt v) t ((((b.registry d).levelRule _ _).mp g).2 j v)
      (fun a => False.elim (Nat.ne_of_lt v a))
  exact b.paidLift m (Nat.le_refl _) t k (fun _ => z)

end Arithmetic.Board
#print axioms Arithmetic.Board.paidLift
#print axioms Arithmetic.Board.advanceLevel

end IHMS2.Internal.Chart
