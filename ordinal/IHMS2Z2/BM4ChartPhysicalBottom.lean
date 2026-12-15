import IHMS2Z2.BM4ChartStampedPanels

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

variable {points step : Obj hM X → Obj hM X → Prop}

theorem bottom (d : 0 < w) (a : Binary points) (z : Binary step) :
    (b.layer d 0 a z).Bottom := by
  refine ⟨b.colors d,b.drops d _,?_⟩
  intro F m
  have g (i) : b.Geom 1 (row F i) := (m i).1
  obtain ⟨R,t⟩ := tabulate (f := fun i => Tape.bound (tape (row F i)))
    (by unfold Tape.bound tape; repeat' pair_rule)
  obtain ⟨A,u,h⟩ := Rank.beyond R (fun i => by rw [t];exact (g i).1.1.1)
  obtain ⟨B,r,v⟩ := Stamp.beyondOne u
  let S := couple A A
  have e : left S = A := left_couple ..
  have p (i) : Before (Tape.bound (tape (row F i))) (left S) := by
    rw [e,←t]
    exact h i
  have f : Before (left S) B := by rw [e];exact v
  have l : Invariant (fun i => b.Stamped d S B (row F i)) := by
    intro _ _ _ _
    apply b.stampedDef <;> code_solve
  obtain ⟨G,k⟩ := chooseAll (P := fun i => b.Stamped d S B (row F i)) l
    (fun i => b.getStamped d (g i) (p i) f r)
  exact ⟨G,fun i => b.stampedSorted (g i) (p i) (k i),fun i _ => b.stampedChild (k i),
    fun i j => b.stampedSign (g i) (g j) (p i) (p j) (k i) (k j)⟩

end Arithmetic.Board
#print axioms Arithmetic.Board.bottom

end IHMS2.Internal.Chart
