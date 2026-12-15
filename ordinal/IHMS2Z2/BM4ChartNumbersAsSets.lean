import IHMS2Z2.BM4ChartDiagonal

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

theorem NumExpr.up (d : NumExpr X f) : NumExpr X (fun v => f (fst v)) :=
  NumExpr.pull (f := f) d (input X).fst

theorem SetExpr.up (d : SetExpr X U) : SetExpr X (fun v => U (fst v)) :=
  SetExpr.pull (U := U) d (input X).fst

theorem NumExpr.up2 (d : NumExpr X f) : NumExpr X (fun v => f (fst (fst v))) :=
  NumExpr.pull (f := f) d (input X).fst.fst

theorem SetExpr.up2 (d : SetExpr X U) : SetExpr X (fun v => U (fst (fst v))) :=
  SetExpr.pull (U := U) d (input X).fst.fst

theorem NumExpr.up3 (d : NumExpr X f) : NumExpr X (fun v => f (fst (fst (fst v)))) :=
  NumExpr.pull (f := f) d (input X).fst.fst.fst

theorem SetExpr.up3 (d : SetExpr X U) : SetExpr X (fun v => U (fst (fst (fst v)))) :=
  SetExpr.pull (U := U) d (input X).fst.fst.fst

theorem NumExpr.up4 (d : NumExpr X f) : NumExpr X (fun v => f (fst (fst (fst (fst v))))) :=
  NumExpr.pull (f := f) d (input X).fst.fst.fst.fst

theorem SetExpr.up4 (d : SetExpr X U) : SetExpr X (fun v => U (fst (fst (fst (fst v))))) :=
  SetExpr.pull (U := U) d (input X).fst.fst.fst.fst

theorem tokenExists (hM : Theory.Models M Z2) (X : Real M) (n : Num M) :
    ∃ R : Obj hM X, ∀ k, R.has k ↔ k = n := by
  have c : Closed hM X (fun k => k = n) := by unfold Closed; inner_solve
  exact c.make

noncomputable def token (hM : Theory.Models M Z2) (X : Real M) (n : Num M) :=
  Classical.choose (tokenExists hM X n)

theorem has_token (hM : Theory.Models M Z2) (X : Real M) (n k : Num M) :
    (token hM X n).has k ↔ k = n :=
  Classical.choose_spec (tokenExists hM X n) k

theorem tokenEq (e : token hM X n = token hM X m) : n = m := by
  have a := (has_token hM X n n).mpr rfl
  rw [e] at a
  exact (has_token hM X m n).mp a

theorem NumExpr.token (a : NumExpr X f) :
    SetExpr X (fun v => Inner.token hM X (f v)) := by
  apply SetExpr.ofMem
  have d : Form X (fun v => number (snd v) = f (fst v)) := by
    repeat' first | apply NumExpr.up | inner_rule
  exact d.congr fun _ => (has_token ..).symm

noncomputable def read (R : Obj hM X) : Num M := by
  classical
  exact if e : ∃ n, token hM X n = R then e.choose else zero M

theorem read_iff (R : Obj hM X) (k : Num M) :
    read R = k ↔ token hM X k = R ∨ (¬(∃ n, token hM X n = R)) ∧ k = zero M := by
  unfold read
  split
  next h =>
    exact ⟨fun e => .inl (e ▸ h.choose_spec),fun p => p.elim
      (fun a => tokenEq (h.choose_spec.trans a.symm)) (fun a => False.elim (a.1 h))⟩
  next h =>
    exact ⟨fun e => .inr ⟨h,e.symm⟩,fun p => p.elim (fun a => False.elim (h ⟨_,a⟩))
      (fun a => a.2.symm)⟩

@[simp] theorem read_token (hM : Theory.Models M Z2) (X : Real M) (k : Num M) :
    read (token hM X k) = k := (read_iff ..).mpr (.inl rfl)

theorem SetExpr.read (d : SetExpr X U) : NumExpr X (fun v => Inner.read (U v)) := by
  apply NumExpr.ofGraph
  have r : Form X (fun v => token hM X (number (snd v)) = U (fst v) ∨
      (¬∃ n, token hM X n = U (fst v)) ∧ number (snd v) = zero M) := by
    repeat' first | apply SetExpr.up | apply SetExpr.up2 | apply NumExpr.token | inner_rule
  exact r.congr fun _ => (read_iff ..).symm

noncomputable def get (R : Obj hM X) (n : Num M) := read (row R n)

theorem SetExpr.get (s : SetExpr X U) (t : NumExpr X f) :
    NumExpr X (fun v => Inner.get (U v) (f v)) :=
  SetExpr.read (U := fun v => Inner.row (U v) (f v)) (SetExpr.row s t)

macro "code_rule" : tactic => `(tactic| first
  | apply SetExpr.get
  | apply SetExpr.read
  | apply NumExpr.token
  | apply SetExpr.up
  | apply SetExpr.up2
  | apply NumExpr.up2
  | apply SetExpr.up3
  | apply NumExpr.up3
  | apply SetExpr.up4
  | apply NumExpr.up4
  | apply NumExpr.up
  | inner_rule)

macro "code_solve" : tactic => `(tactic| repeat' code_rule)

theorem tabulateNum {f : Num M → Num M} (s : NumExpr X (fun v : OrdType hM => f (number v))) :
    ∃ R : Obj hM X, ∀ n, get R n = f n := by
  obtain ⟨R,r⟩ := tabulate (f := fun n => token hM X (f n))
    (NumExpr.token (f := fun v => f (number v)) s)
  exact ⟨R,fun n => by rw [get,r,read_token]⟩

end Inner

#print axioms Inner.SetExpr.get
#print axioms Inner.tabulateNum

end IHMS2.Internal.Chart
