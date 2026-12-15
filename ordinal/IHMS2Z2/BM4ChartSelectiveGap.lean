import IHMS2Z2.BM4ChartPermissions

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

namespace Problem
variable (P : Problem hM X)
variable {A B C D J Y Z : Obj hM X}

theorem selected (a : P.Absorption) (choice : P.ChoiceOfStep) : (P.system a).Select := by
  intro F d
  obtain ⟨A,G,b,e,s,q⟩ := choice F d
  obtain ⟨R,r⟩ := tabulate (f := fun i => specific (row F (get A i)) (row G i))
    (by unfold specific cell;repeat' pair_rule)
  obtain ⟨B,c,l⟩ := patch R (zero M) (free (row F (get A (zero M))))
  have later (i) (u : i ≠ zero M) :
      row B i = specific (row F (get A i)) (row G i) := (l i u).trans (r i)
  have value (i) : left (row B i) = row F (get A i) := by
    by_cases h : i = zero M
    · rw [h,c,free,left_cell]
    · rw [later _ h,specific,left_cell]
  refine ⟨A,B,b,value,?_,⟨_,c⟩,G,?_,?_⟩
  · intro i j z t _ g
    have u : j ≠ zero M := fun r => below_zero hM _ (r ▸ t)
    change P.allow (row B j) z at g
    rw [later _ u,P.only] at g
    change ¬P.E (left (row B i)) z
    rw [value i]
    exact q i j z t g
  · exact fun i j h v => e i j h (P.sound v)
  · intro i
    refine ⟨i,?_⟩
    change P.allow (row B i) (row G i)
    by_cases h : i = zero M
    · rw [h,c,P.all]
      exact Path.one (s _)
    · rw [later _ h,P.only]
      exact ⟨s i,.inl rfl⟩

theorem origins (a : P.Absorption) (small : P.Small) (F : Obj hM X) :
    (P.system a).Origins (fun i => P.Reach (row F i)) := by
  refine ⟨?_,?_,fun i => small _⟩
  · intro _ _ _ _
    apply P.reachDef <;> code_solve
  intro i x y t g
  have r : Path P.step (fun _ => True) x y := Path.map g (fun _ _ => trivial)
  right
  rcases t with u|u
  · rw [u];exact r
  exact u.append trivial r P.stepDef (by intro _ _;code_solve)

theorem stepBad (a : P.Absorption) (images : P.Images) : (P.system a).StepBad := by
  intro F b
  obtain ⟨G,g,r⟩ := images F b
  refine ⟨G,g,fun j => ?_⟩
  obtain ⟨i,e⟩ := r j
  exact ⟨i,Path.one e⟩

theorem selectiveGap (small : P.Small) (a : P.Absorption) (images : P.Images)
    (choice : P.ChoiceOfStep) (F : Obj hM X) : ¬P.Bad F := by
  intro b
  exact (P.system a).noBadOrigins (P.origins a small F) (P.stepBad a images)
    (P.selected a choice) ⟨F,b,fun i => ⟨i,.inl rfl⟩⟩

end Problem
end Inner
#print axioms Inner.Problem.selected
#print axioms Inner.Problem.selectiveGap

end IHMS2.Internal.Chart
