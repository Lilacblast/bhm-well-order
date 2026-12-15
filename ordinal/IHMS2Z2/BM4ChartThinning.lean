import IHMS2Z2.BM4ChartNumbersAsSets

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

def Inc (A : Obj hM X) := ∀ i j, below i j → below (get A i) (get A j)

theorem incDef : Query (@Inc M hM X) := by
  intro U a
  unfold Inc
  code_solve

theorem incOfSteps (A : Obj hM X) (e : ∀ i, below (get A i) (get A (succ i))) :
    Inc A := by
  intro i
  have c : Closed hM X (fun j => below i j → below (get A i) (get A j)) := by
    unfold Closed
    code_solve
  apply c.ambient.ind hM
  · exact fun t => (below_zero hM _ t).elim
  intro j ih l
  rcases (below_succ hM _ _).mp l with u|rfl
  · exact below_trans hM (ih u) (e j)
  · exact e _

theorem Closed.atNum {P : Num M → Prop} (d : Closed hM X P) (s : NumExpr X f) :
    Form X (fun v => P (f v)) := by
  unfold Closed at d
  apply (NumExpr.use (f := f) s (P := fun _ x => P (number x)) (d.pull (input X).snd)).congr
  intro v
  simp

theorem thin {P : Num M → Prop} (d : Closed hM X P) (u : ∀ n, ∃ j, below n j ∧ P j) :
    ∃ A : Obj hM X, Inc A ∧ ∀ i, P (get A i) := by
  have t : Transition (fun _ (R S : Obj hM X) => below (read R) (read S)) := by
    intro _ _ _ _ _ _
    code_solve
  have a : Invariant (fun _ (R : Obj hM X) => P (read R)) := by
    intro _ _ _ _
    apply d.atNum
    code_solve
  obtain ⟨j,_,b⟩ := u (zero M)
  obtain ⟨A,_,w⟩ := dc (P := fun _ R => P (read R))
    (L := fun _ R S => below (read R) (read S)) (R := token hM X j)
    a t (by rw [read_token]; exact b) (by
      intro _ R _
      obtain ⟨k,l,q⟩ := u (read R)
      exact ⟨token hM X k,by rw [read_token];exact q,by rw [read_token];exact l⟩)
  exact ⟨A,incOfSteps A (fun i => (w i).2),fun i => (w i).1⟩

theorem subseq (R A : Obj hM X) : ∃ B, ∀ i, row B i = row R (get A i) := by
  apply tabulate
  code_solve

theorem subnums (R A : Obj hM X) : ∃ B : Obj hM X, ∀ i, get B i = get R (get A i) := by
  apply tabulateNum
  code_solve

theorem incSub {A B C : Obj hM X} (a : Inc A) (b : Inc B)
    (e : ∀ i, get C i = get A (get B i)) : Inc C := by
  intro i j l
  rw [e,e]
  exact a _ _ (b i j l)

theorem chooseNumbers {P : Num M → Num M → Prop}
    (d : Form X (fun v : OrdType hM => P (number (fst v)) (number (snd v))))
    (e : ∀ i, ∃ n, P i n) :
    ∃ A : Obj hM X, ∀ i, P i (get A i) := by
  have c : Invariant (fun i (S : Obj hM X) => P i (read S)) := by
    intro f U a b
    have s : NumExpr X (fun v => read (U v)) := SetExpr.read b
    apply (NumExpr.two (f := f) (g := fun v => read (U v)) a s
      (P := fun _ x y => P (number x) (number y))
      (by apply (d.pull ((input X).fst.snd.pack (input X).snd)).congr;intro x;simp)).congr
    intro x
    simp
  apply chooseAll (P := fun i S => P i (read S)) c
  intro i
  obtain ⟨k,t⟩ := e i
  exact ⟨token hM X k,by rw [read_token];exact t⟩

end Inner
#print axioms Inner.thin
#print axioms Inner.chooseNumbers

end IHMS2.Internal.Chart
