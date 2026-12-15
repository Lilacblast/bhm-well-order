import IHMS2Z2.BM4ChartShiftAction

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

namespace Grid
open Mirror
variable {w h j : Nat} {i k l : Num M}

open scoped Classical
open Word Letter
variable {P Q s b d : Obj hM X}

def Plain (P A : Obj hM X) :=
  ∀ i, below i (len A) → OrdinaryOrMark (Tape.count P) (item A i)

theorem plainDef : Binary (@Plain M hM X) := by
  intro _ _ _ _
  unfold Plain Tape.count
  repeat' first | apply Letter.plainDef | apply lenDef | apply itemDef | code_rule

theorem Plain.fits (t : Plain P A) : Tape.Typed P A := fun i l => fit (t i l)

def Live (w h : Nat) (A : Obj hM X) (n : Num M) :=
  ∃ k, n = pos w h k ∧ Gate w A h (zero M) k

theorem liveDef (w h : Nat) (a : SetExpr X U) (e : NumExpr X f) :
    Form X (fun t => Live w h (U t) (f t)) := by
  unfold Live
  repeat' first | apply posDef | apply gateDef | code_rule

noncomputable def base (w h : Nat) (A : Obj hM X) := item A (pos w h (zero M))

noncomputable def moveAt (w h : Nat) (P A : Obj hM X) (n : Num M) :=
  if n = pos w h (zero M) then num hM X (zero M)
  else if Live w h A n then shift (Tape.count P) (payload (base w h A)) (item A n)
  else item A n

theorem moveAtDef (w h : Nat) (a : SetExpr X U) (b : SetExpr X V) (e : NumExpr X f) :
    SetExpr X (fun t => moveAt w h (U t) (V t) (f t)) := by
  unfold moveAt Tape.count base payload
  repeat' first | apply liveDef | apply shiftDef | apply SetExpr.branch | apply itemDef |
    apply lenDef | pair_rule

noncomputable def move (w h : Nat) (P A : Obj hM X) :=
  couple (left A) (array (moveAt w h P A))

theorem moveDef (w h : Nat) (a : SetExpr X U) (b : SetExpr X V) :
    SetExpr X (fun t => move w h (U t) (V t)) := by
  apply SetExpr.couple (SetExpr.left b)
  apply SetExpr.arrayOf (f := fun v => moveAt w h (U v) (V v))
  apply moveAtDef <;> code_solve

@[simp] theorem moveLength (w h : Nat) (P A : Obj hM X) : len (move w h P A) = len A := by
  simp [move,len]

theorem moveItem (w h : Nat) (P A : Obj hM X) (i : Num M) :
    item (move w h P A) i = moveAt w h P A i := by
  rw [item,move,right_couple]
  exact arrayRow (f := moveAt w h P A) (by apply moveAtDef <;> code_solve) i

theorem promotes (a : Plain P A) (g : Tape.Good P)
    (z : base w h A = num hM X n) : Promoted w h P A (move w h P A) n := by
  refine ⟨g,a.fits,moveLength ..,?_⟩
  intro i r
  rw [moveItem,moveAt,z,role]
  by_cases l : i = pos w h (zero M)
  · rw [if_pos l,if_pos l,Act,l]
    exact ⟨z,rfl⟩
  rw [if_neg l,if_neg l]
  unfold Live
  by_cases t : ∃ k, i = pos w h k ∧ Gate w A h (zero M) k
  · rw [if_pos t,if_pos t,Act]
    simpa only [num,payload_field] using shifted n (a i r)
  rw [if_neg t,if_neg t,Act]

theorem embedding (c : TrueArithmetic M) (u : h < w) (a : Plain P A) (v : Plain Q B)
    (g : Tape.Good P) (r : Tape.Good Q)
    (e : base w h A = num hM X n) (f : base w h B = num hM X n)
    (p : Before (Tape.bound P) (left s)) (q : Before (Tape.bound Q) (left s)) :
    (lex (order hM X)).le (Tape.printWord P A) (Tape.printWord Q B) ↔
      (lex (order hM X)).le (Tape.printWord (Tape.push P s b) (move w h P A))
        (Tape.printWord (Tape.push Q s d) (move w h Q B)) :=
  promotedOrder c u (promotes a g e) (promotes v r f) p q

end Grid
end Inner
#print axioms Inner.Grid.moveDef
#print axioms Inner.Grid.embedding

end IHMS2.Internal.Chart
