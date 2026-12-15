import IHMS2Z2.BM4ChartInnerStructure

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

open Item1StructuralExample (SortName)

theorem Form.truth (X : Real M) : Form (hM := hM) X (fun _ => True) :=
  ((input X).eq (input X)).congr fun _ => by simp

theorem Form.false (X : Real M) : Form (hM := hM) X (fun _ => False) :=
  (Form.truth X).not.congr fun _ => by simp

theorem AssignmentExpr.relation {η : OrdType hM → Env (model hM X) B F}
    (e : AssignmentExpr η) : ∀ xs : Arguments sig B F [N,S],
      Form X (fun v => (model hM X).relInterp () (xs.eval (η v)))
  | .cons x (.cons y .nil) => SetExpr.mem (X := X)
      (U := fun v => y.eval (η v)) (f := fun v => x.eval (η v)) (e.term y) (e.term x)

theorem AssignmentExpr.formula {η : OrdType hM → Env (model hM X) B F}
    (e : AssignmentExpr η) (φ : Formula sig B F) :
    Form X (fun v => φ.satisfies (η v)) := by
  induction φ with
  | falsum => exact Form.false X
  | truth => exact Form.truth X
  | rel r xs =>
    cases r
    exact e.relation xs
  | equal x y => exact (e.term x).eq (e.term y)
  | neg _ ih => exact (ih e).not
  | conj _ _ a b => exact (a e).and (b e)
  | disj _ _ a b => exact (a e).or (b e)
  | imp _ _ a b => exact (a e).imp (b e)
  | iff _ _ a b => exact (a e).iff (b e)
  | forallE s φ ih =>
    simp only [Formula.satisfies]
    cases s with
    | num =>
      apply Form.allN
      exact ih (e.push (s := N) (u := fun v => number (snd v)) (Var.number (input X).snd))
    | set =>
      apply Form.allS
      exact ih (e.push (s := S) (u := fun v => decode X (snd v)) (SetExpr.decoded (input X).snd))
  | existsE s φ ih =>
    simp only [Formula.satisfies]
    cases s with
    | num =>
      apply Form.exN
      exact ih (e.push (s := N) (u := fun v => number (snd v)) (Var.number (input X).snd))
    | set =>
      apply Form.exS
      exact ih (e.push (s := S) (u := fun v => decode X (snd v)) (SetExpr.decoded (input X).snd))

theorem openAt (η : Env (model hM X) [] F) (φ : OpenFormula sig (N :: F)) :
    Closed hM X (fun n => φ.satisfies (η.pushFree (sort := N) n)) :=
  ((AssignmentExpr.const η).pushFree (s := N) (u := number) (NumExpr.decode X)).formula φ

end Inner

#print axioms Inner.openAt

end IHMS2.Internal.Chart
