import IHMS2Z2.BM4ChartPhysicalRegistry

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

variable {a b c d e f x y z u v w : OrdType hM}

open OP Machine
variable {X : Real M}

namespace Inner

variable {i j k : OrdType hM → OrdType hM} {f g : OrdType hM → Num M}
variable {p r : OrdType hM → Prop}

variable {U V W : OrdType hM → SetOf hM X}

variable {R S T : SetOf hM X}

variable {L : Num M → SetOf hM X → SetOf hM X → Prop}
variable {i' j' n m : Num M}
open DiagramColumns (below_succ below_zero)

variable {A B C D F G Y Z : Obj hM X}
variable {E H : Obj hM X → Obj hM X → Prop}

namespace Tape
variable {P Q R : Obj hM X}

noncomputable def emptyWith (R : Obj hM X) :=
  couple (token hM X (zero M)) (couple R R)

@[simp] theorem emptyCount (R : Obj hM X) :
    count (emptyWith R) = zero M := by simp [emptyWith,count,Word.len]

theorem emptyGood (e : Rank R) : Good (emptyWith R) := by
  unfold Good
  rw [emptyCount]
  refine ⟨?_,fun _ d => (below_zero hM _ d).elim,fun _ _ _ d => (below_zero hM _ d).elim⟩
  simpa only [emptyWith,bound,right_couple,left_couple] using e

theorem initial (hM : Theory.Models M Z2) (X : Real M) :
    ∃ P : Obj hM X, Good P ∧ count P = succ (zero M) := by
  obtain ⟨A,a,_⟩ := Rank.first hM X
  obtain ⟨B,r,b⟩ := Stamp.beyondOne a
  obtain ⟨C,s,c⟩ := Stamp.beyondOne r
  refine ⟨push (emptyWith A) (couple B A) C,(emptyGood a).push ?_ ?_ s,?_⟩
  · simpa only [emptyWith,bound,right_couple,left_couple] using b
  · simpa only [left_couple] using c
  simp

theorem fromEmpty (v : count P = succ (zero M)) (R : Obj hM X) :
    Extends (emptyWith R) P (zero M) := by
  simp only [Extends,Prefix,emptyCount,v]
  exact ⟨⟨below_trans hM (self_succ hM _) (self_succ hM _),
    fun i l => (below_zero hM i l).elim⟩,self_succ hM _,self_succ hM _⟩

end Tape
end Inner
#print axioms Inner.Tape.initial
#print axioms Inner.Tape.fromEmpty

end IHMS2.Internal.Chart
