import IHMS2Z2.BM4ChartProblem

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

noncomputable def cell (x y : Obj hM X) (n : Num M) :=
  couple x (couple (token hM X n) y)
noncomputable def flag (c : Obj hM X) := read (left (right c))
noncomputable def target (c : Obj hM X) := right (right c)
noncomputable def vacant (hM : Theory.Models M Z2) (X : Real M) :=
  cell (token hM X (zero M)) (token hM X (zero M)) (succ (succ (zero M)))
noncomputable def free (x : Obj hM X) := cell x x (zero M)
noncomputable def specific (x y : Obj hM X) := cell x y (succ (zero M))

def allow (c y : Obj hM X) :=
  (flag c = zero M ∧ P.Before (left c) y) ∨
  (flag c = succ (zero M) ∧ P.Via (left c) (target c) y)

@[simp] theorem left_cell (A B : Obj hM X) (n) : left (cell A B n) = A := by
  simp [cell]

@[simp] theorem flag_cell (A B : Obj hM X) (n) : flag (cell A B n) = n := by
  simp [cell,flag]

@[simp] theorem target_cell (A B : Obj hM X) (n) : target (cell A B n) = B := by
  simp [cell,target]

theorem freeDef : Action (@free M hM X) := by
  intro U a
  unfold free cell
  repeat' pair_rule

theorem allowDef : Binary P.allow := by
  intro U V a b
  unfold allow flag target
  repeat' first | apply P.beforeDef | apply P.viaDef | pair_rule

theorem all (A B : Obj hM X) : P.allow (free A) B ↔ P.Before A B := by
  simp [allow,free,below_ne hM (self_succ hM (zero M))]

theorem only (A B C : Obj hM X) : P.allow (specific A B) C ↔ P.Via A B C := by
  simp [allow,specific,Ne.symm (below_ne hM (self_succ hM (zero M)))]

theorem none (A : Obj hM X) : ¬P.allow (vacant hM X) A := by
  simp [allow,vacant,Ne.symm (below_ne hM (zero_below hM (succ (zero M)))),
    Ne.symm (below_ne hM (self_succ hM (succ (zero M))))]

theorem live (A : Obj hM X) : free A ≠ vacant hM X := by
  intro e
  have w := congrArg flag e
  simp only [free,vacant,flag_cell] at w
  exact below_ne hM (zero_below hM _) w

noncomputable def system (a : P.Absorption) : Gap hM X where
  E := P.E
  V := P.V
  G := P.Before
  mass := P.mass
  eDef := P.eDef
  vDef := P.vDef
  gDef := P.beforeDef
  massDef := P.massDef
  cmp := P.total
  vt := P.trans
  sound := P.sound
  fall := fun {_ _} h => Path.drops h P.massDef P.decr
  absorb := a
  vacant := vacant hM X
  val := left
  free := free
  allow := P.allow
  valDef := fun d => SetExpr.left d
  freeDef := freeDef
  allowDef := P.allowDef
  live := live
  eval := fun x => left_cell x x _
  all := P.all
  none := P.none
  sub := by
    rintro _ _ (⟨_,r⟩|⟨_,s⟩)
    · exact r
    · exact P.viaBefore s
  down := by
    rintro _ _ _ (⟨e,r⟩|⟨e,s⟩) v b
    · exact .inl ⟨e,P.combine v b r⟩
    · exact .inr ⟨e,P.viaDown s v b⟩

end Problem
end Inner

#print axioms Inner.Problem.system

end IHMS2.Internal.Chart
