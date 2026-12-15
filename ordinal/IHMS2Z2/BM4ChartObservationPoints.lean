import IHMS2Z2.BM4ChartObservationWindow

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

def CompareAt (d : 0 < w) (h : Nat) (y : Num M) (P A : Obj hM X) :=
  b.Occurs d h P y (left A) ∧
    (∀ x, b.Portion h P y x → (Ω).le (left A) (b.atCol d h P x)) ∧
    right A = b.atCol d h P y

theorem compareAtDef (d : 0 < w) (h) : Transition (b.CompareAt d h) := by
  intro _ _ _ _ _ _
  unfold CompareAt
  repeat' first | apply b.occursDef | apply b.portionDef | apply (Ω).defn |
    apply b.colDef | pair_rule

def Samples (d : 0 < w) (h : Nat) (P A : Obj hM X) :=
  ∃ y, b.Visit h P y ∧ Pick (b.CompareAt d h) y P A

theorem sampleDef (d : 0 < w) (h) : Binary (b.Samples d h) := by
  intro _ _ _ _
  unfold Samples
  apply Form.exN
  apply Scheme.and
  · apply b.visitDef <;> code_solve
  apply Transition.pick (L:=b.CompareAt d h) (b.compareAtDef d h) <;> code_solve

theorem sampleExists (d : 0 < w) (v : b.Visit h P y) :
    ∃ A, Pick (b.CompareAt d h) y P A := by
  apply Transition.take (L:=b.CompareAt d h) (b.compareAtDef d h)
  have r : Query (b.Occurs d h P y) := by
    intro _ _
    apply b.occursDef <;> code_solve
  obtain ⟨m,g,l⟩ := (Ω).finiteLeast (P:=b.Occurs d h P y) r (b.occursBounded d v)
    ⟨_,y,Or.inr (.inl rfl),rfl⟩
  refine ⟨couple m (b.atCol d h P y),?_⟩
  rw [CompareAt,left_couple,right_couple]
  exact ⟨g,fun x t => l _ ⟨x,t,rfl⟩,rfl⟩

theorem finiteSamples (d : 0 < w) (h) (P) : Seq.Bounded (b.Samples d h P) := by
  apply Seq.finiteMap (P:=fun i A => Pick (b.CompareAt d h) i P A) _ _
    (b.O.width (idOf P))
  · rintro z ⟨i,v,t⟩
    exact ⟨i,v.2.1.2.2,t⟩
  · intro _ _ _ _
    apply Transition.pick (L:=b.CompareAt d h) (b.compareAtDef d h) <;> code_solve
  exact fun _ _ _ e f => e.single f

theorem capped (g : b.Geom h P) (a : b.Samples d h P A) :
    (Ω).le (left A) (b.value d P) := by
  obtain ⟨y,_,e⟩ := a
  have r := e.1.2.1 _ (.inl rfl)
  rw [atCol,b.focusPage] at r
  exact (Ω).tr r ((b.pageRoot d g).le _)

noncomputable def observe (d : 0 < w) (h) :=
  b.observations d (b.sampleDef d (h+1)) (b.returnDef d h)

noncomputable def deck (d : 0 < w) (h) :=
  b.layer d h (b.sampleDef d (h+1)) (b.returnDef d h)

end Arithmetic.Board
#print axioms Arithmetic.Board.sampleDef
#print axioms Arithmetic.Board.sampleExists
#print axioms Arithmetic.Board.finiteSamples
#print axioms Arithmetic.Board.capped
#print axioms Arithmetic.Board.deck

end IHMS2.Internal.Chart
