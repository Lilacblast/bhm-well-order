import IHMS2Z2.BM4ChartObservationLinks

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


theorem chosenDef (a : Obj hM X) (h : Nat) :
    Binary (fun P Q => b.Chosen h P Q a) := by
  intro _ _ _ _
  unfold Chosen Ops.track Ops.node idOf tape Tape.key Tape.slot
  repeat' board_rule b

def Rep (d : 0 < w) (h : Nat) (a : Obj hM X) (x : Num M) (P Q : Obj hM X) :=
  (b.registry d).Level h Q ∧ b.Chosen (h+1) (b.focus P x) Q a

theorem repDef (d : 0 < w) (h : Nat) (a : Obj hM X) :
    Transition (b.Rep d h a) := by
  intro _ _ _ _ _ _
  unfold Rep
  apply Scheme.and
  · apply (b.registry d).levelDef;assumption
  apply b.chosenDef
  · apply b.focusDef <;> assumption
  assumption

def Reps (d : 0 < w) (h : Nat) (a P Q : Obj hM X) :=
  ∃ x, b.Entry (h+1) P x ∧ Pick (b.Rep d h a) x P Q

theorem repsDef (d : 0 < w) (h) (a : Obj hM X) :
    Binary (b.Reps d h a) := by
  intro _ _ _ _
  unfold Reps
  apply Form.exN
  apply Scheme.and
  · apply b.entryDef <;> code_solve
  apply Transition.pick (L:=b.Rep d h a) (b.repDef d h a) <;> code_solve

theorem repsFinite (d : 0 < w) (h) (a P : Obj hM X) :
    Inner.Seq.Bounded (b.Reps d h a P) := by
  apply Inner.Seq.finiteMap (P:=fun i Q => Pick (b.Rep d h a) i P Q) _ _
    (b.O.width (idOf P))
  · rintro Q ⟨x,f,t⟩
    exact ⟨x,f.1.2.1.2.2,t⟩
  · intro _ _ _ _
    apply Transition.pick (L:=b.Rep d h a) (b.repDef d h a) <;> code_solve
  exact fun _ _ _ e f => e.single f

theorem repStep (g : (b.registry d).Level h P) (r : b.Reps d h a P Q) :
    b.ReturnStep d h P Q := by
  obtain ⟨x,t,⟨q,v⟩,_⟩ := r
  exact ⟨g,x,t,q,b.chosenProj v⟩

theorem extractRep (l : h+1 ≤ w) (g : (b.registry d).Level h P)
    (u : Rank a) (v : Before (Tape.bound (tape P)) a) (m : b.Samples d (h+1) P B) :
    ∃ Q, b.Reps d h a P Q ∧ b.Through d (h+1) a Q (left B) (right B) := by
  obtain ⟨y,t,z⟩ := m
  obtain ⟨x,e,f⟩ := b.branchChoice t
  obtain ⟨Q,r⟩ := Transition.take (L:=b.Rep d h a) (b.repDef d h a)
    (n:=x) (U':=P) (b.projectAt l g e.1.2.1 u v)
  exact ⟨Q,⟨x,e,r⟩,b.throughFrom g.1 r.1.1.1 e r.1.2 t f
    ⟨z.1.2.1,by rw [z.1.2.2];exact (Ω).refl _⟩⟩

theorem useRep (g : (b.registry d).Level h P) (r : b.Reps d h a P Q)
    (c : (Ω).le A (b.value d P)) (e : b.Through d (h+1) a Q A B) :
    b.Seen d (h+1) P A B := by
  obtain ⟨x,t,⟨q,v⟩,_⟩ := r
  exact b.seenFrom g.1 q.1 t v c e

end Arithmetic.Board
#print axioms Arithmetic.Board.repsDef
#print axioms Arithmetic.Board.repsFinite
#print axioms Arithmetic.Board.repStep
#print axioms Arithmetic.Board.extractRep
#print axioms Arithmetic.Board.useRep

end IHMS2.Internal.Chart
