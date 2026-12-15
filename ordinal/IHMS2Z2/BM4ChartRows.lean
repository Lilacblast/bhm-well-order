import IHMS2Z2.BM4ChartSelection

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

theorem rowExists (R : SetOf hM X) (n : Num M) :
    ∃ T : SetOf hM X, ∀ k, T.has k ↔ R.has (pair n k) := by
  apply Closed.make
  unfold Closed
  inner_form

noncomputable def row (R : SetOf hM X) (n : Num M) := Classical.choose (rowExists R n)

theorem row_has (R : SetOf hM X) (n k : Num M) :
    (row R n).has k ↔ R.has (pair n k) := Classical.choose_spec (rowExists R n) k

theorem SetExpr.row (a : SetExpr X U) (b : NumExpr X f) :
    SetExpr X (fun v => Inner.row (U v) (f v)) := by
  intro i g t d
  exact (a (i := i) (f := fun v => pair (f (i v)) (g v)) t (NumExpr.pair (f := fun v => f (i v)) (NumExpr.pull (f := f) b t) d)).congr fun _ => (row_has ..).symm

macro "inner_rule" : tactic => `(tactic|
  first
    | apply SetExpr.row
    | apply SetExpr.before
    | inner_atom)
macro "inner_solve" : tactic => `(tactic| repeat' inner_rule)

theorem rows {p : Num M → Num M → Prop}
    (d : Form X (fun v : OrdType hM => p (number (fst v)) (number (snd v)))) :
    ∃ R : SetOf hM X, ∀ n k, (row R n).has k ↔ p n k := by
  have c : Closed hM X (fun j => ∃ n k, j = pair n k ∧ p n k) := by
    unfold Closed
    apply Form.exN
    apply Form.exN
    apply Scheme.and
    · inner_solve
    apply (d.pull ((input X).fst.snd.pack (input X).snd)).congr
    intro x
    simp
  obtain ⟨R,r⟩ := c.make
  refine ⟨R,fun n k => ?_⟩
  rw [row_has,r]
  constructor
  · rintro ⟨x,y,e,l⟩
    obtain ⟨rfl,rfl⟩ := DiagramPairing.injective hM e
    exact l
  · exact fun t => ⟨_,_,rfl,t⟩

theorem tabulate {f : Num M → SetOf hM X}
    (s : SetExpr X (fun v => f (number v))) : ∃ R : SetOf hM X, ∀ n, row R n = f n := by
  obtain ⟨R,r⟩ := rows (p := fun i j => (f i).has j)
    (s (input X).fst (Var.number (input X).snd))
  exact ⟨R,fun n => SetOf.ext (r n)⟩

end Inner
#print axioms Inner.rows

end IHMS2.Internal.Chart
