import IHMS2Z2.BM4ChartInnerSets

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

abbrev Domain (hM : Theory.Models M Z2) (X : Real M) : SortName → Type
  | .num => Num M
  | .set => SetOf hM X

abbrev model (hM : Theory.Models M Z2) (X : Real M) : Structure sig where
  Carrier := Domain hM X
  nonempty
    | .num => ⟨zero M⟩
    | .set => ⟨decode X (bot hM)⟩
  funcInterp
    | .zero, .nil => zero M
    | .succ, .cons x .nil => succ x
    | .add, .cons x (.cons y .nil) => plus x y
    | .mul, .cons x (.cons y .nil) => times x y
  relInterp
    | (), .cons n (.cons P .nil) => P.has n

def Expr (hM : Theory.Models M Z2) (X : Real M) :
    (s : sig.SortSymbol) → (OrdType hM → Domain hM X s) → Prop
  | .num, f => NumExpr X f
  | .set, f => SetExpr X f

theorem Expr.const (x : Domain hM X s) : Expr hM X s (fun _ => x) := by
  cases s with
  | num => exact NumExpr.const X x
  | set => exact SetExpr.const x

theorem Expr.pull {u : OrdType hM → Domain hM X s} (e : Expr hM X s u)
    (d : Var X i) : Expr hM X s (fun v => u (i v)) := by
  cases s with
  | num => exact NumExpr.pull e d
  | set => exact SetExpr.pull e d

theorem Expr.eq {u w : OrdType hM → Domain hM X s} (e : Expr hM X s u)
    (d : Expr hM X s w) : Form X (fun v => u v = w v) := by
  cases s with
  | num => exact NumExpr.eq e d
  | set => exact SetExpr.eq e d

structure AssignmentExpr (η : OrdType hM → Env (model hM X) B F) : Prop where
  bound : ∀ {s} (a : Variable B s), Expr hM X s (fun v => (η v).boundVal a)
  free : ∀ {s} (a : Variable F s), Expr hM X s (fun v => (η v).freeVal a)

variable {η : OrdType hM → Env (model hM X) B F}

theorem AssignmentExpr.const (η : Env (model hM X) B F) :
    AssignmentExpr (fun _ => η) := ⟨fun _ => Expr.const _,fun _ => Expr.const _⟩

theorem AssignmentExpr.push (e : AssignmentExpr η) {u : OrdType hM → Domain hM X s}
    (a : Expr hM X s u) :
    AssignmentExpr (fun v => (η (fst v)).pushBound (sort := s) (u v)) := by
  constructor
  · intro t j
    cases j with
    | here => exact a
    | there i => exact (e.bound i).pull (input X).fst
  · exact fun j => (e.free j).pull (input X).fst

theorem AssignmentExpr.pushFree (e : AssignmentExpr η) {u : OrdType hM → Domain hM X s}
    (a : Expr hM X s u) :
    AssignmentExpr (fun v => (η v).pushFree (sort := s) (u v)) := by
  constructor
  · exact fun j => e.bound j
  · intro t j
    cases j with
    | here => exact a
    | there i => exact e.free i

theorem AssignmentExpr.term (e : AssignmentExpr η) :
    ∀ {s} (u : Term sig B F s), Expr hM X s (fun v => u.eval (η v))
  | _, .bvar a => e.bound a
  | _, .fvar a => e.free a
  | _, .app Func.zero .nil => NumExpr.const X (zero M)
  | _, .app Func.succ (.cons x .nil) =>
    NumExpr.succ (X := X) (f := fun v => x.eval (η v)) (term e x)
  | _, .app Func.add (.cons x (.cons y .nil)) =>
    NumExpr.plus (X := X) (f := fun v => x.eval (η v)) (g := fun v => y.eval (η v)) (term e x) (term e y)
  | _, .app Func.mul (.cons x (.cons y .nil)) =>
    NumExpr.times (X := X) (f := fun v => x.eval (η v)) (g := fun v => y.eval (η v)) (term e x) (term e y)

end Inner

#print axioms Inner.AssignmentExpr.term

end IHMS2.Internal.Chart
