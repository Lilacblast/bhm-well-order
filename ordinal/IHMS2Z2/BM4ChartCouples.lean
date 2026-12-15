import IHMS2Z2.BM4ChartPaths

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

def Joint (R S : Obj hM X) (j : Num M) :=
  (∃ k, j = pair (zero M) k ∧ R.has k) ∨
  ∃ k, j = pair (succ (zero M)) k ∧ S.has k

theorem jointExists (R S : Obj hM X) : ∃ T : Obj hM X, ∀ j, T.has j ↔ Joint R S j := by
  have d : Closed hM X (Joint R S) := by
    unfold Closed Joint
    code_solve
  exact d.make

noncomputable def couple (R S : Obj hM X) := Classical.choose (jointExists R S)

noncomputable def left (R : Obj hM X) := row R (zero M)
noncomputable def right (R : Obj hM X) := row R (succ (zero M))

theorem hasCouple (R S : Obj hM X) (i : Num M) :
    (couple R S).has i ↔ Joint R S i := Classical.choose_spec (jointExists R S) i

theorem SetExpr.couple (a : SetExpr X U) (b : SetExpr X V) :
    SetExpr X (fun v => Inner.couple (U v) (V v)) := by
  apply SetExpr.ofMem
  apply Scheme.congr (p := fun v => Joint (U (fst v)) (V (fst v)) (number (snd v)))
  · unfold Joint
    code_solve
  exact fun _ => (hasCouple ..).symm

theorem SetExpr.left (a : SetExpr X U) : SetExpr X (fun v => Inner.left (U v)) := by
  unfold Inner.left;code_solve

theorem SetExpr.right (a : SetExpr X U) : SetExpr X (fun v => Inner.right (U v)) := by
  unfold Inner.right;code_solve

@[simp] theorem left_couple (R S : Obj hM X) : left (couple R S) = R := by
  apply SetOf.ext
  intro j
  rw [left,row_has,hasCouple]
  constructor
  · rintro (⟨k,e,h⟩|⟨k,e,_⟩)
    · rw [(DiagramPairing.injective hM e).2];exact h
    · exact (below_ne hM (self_succ hM _) (DiagramPairing.injective hM e).1).elim
  exact fun a => .inl ⟨j,rfl,a⟩

@[simp] theorem right_couple (R S : Obj hM X) : right (couple R S) = S := by
  apply SetOf.ext
  intro j
  rw [right,row_has,hasCouple]
  constructor
  · rintro (⟨k,e,_⟩|⟨k,e,h⟩)
    · exact (below_ne hM (self_succ hM _) (DiagramPairing.injective hM e).1.symm).elim
    · rw [(DiagramPairing.injective hM e).2];exact h
  exact fun a => .inr ⟨j,rfl,a⟩

macro "pair_rule" : tactic => `(tactic| first
  | apply SetExpr.left
  | apply SetExpr.right
  | apply SetExpr.couple
  | code_rule)

end Inner

#print axioms Inner.SetExpr.couple
#print axioms Inner.left_couple
#print axioms Inner.right_couple

end IHMS2.Internal.Chart
