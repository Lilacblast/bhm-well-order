import IHMS2Z2.BM4ChartDomination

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

variable {U W : OrdType hM → SetOf hM X}

variable {R S T : SetOf hM X}

variable {L : Num M → SetOf hM X → SetOf hM X → Prop}
variable {i' j' n m : Num M}
open DiagramColumns (below_succ below_zero)

def Well (E : Obj hM X → Obj hM X → Prop) (A : Obj hM X → Prop) :=
  ∀ F, (∀ i, A (row F i)) → ¬Seq.Thin E F

def Images (E : Obj hM X → Obj hM X → Prop) (F : Obj hM X) (x : Obj hM X) :=
  ∃ i, E (row F i) x

theorem imagesDef {E : Obj hM X → Obj hM X → Prop} (d : Binary E) : Binary (Images E) := by
  intro _ _ _ _
  unfold Images
  repeat' first | apply d | code_rule

structure View (hM : Theory.Models M Z2) (X : Real M) where
  le : Obj hM X → Obj hM X → Prop
  leDef : Binary le
  total : ∀ x y, le x y ∨ le y x
  tr : ∀ {x y z}, le x y → le y z → le x z
  value : Obj hM X → Obj hM X
  valDef : Action value
  points : Obj hM X → Obj hM X → Prop
  ptsDef : Binary points
  mass : Obj hM X → Num M
  massDef : Weight mass
  step : Obj hM X → Obj hM X → Prop
  stepDef : Binary step

namespace View
variable (O : View hM X)
variable {A : Obj hM X → Prop}
variable {B C F Y Z s' p' x' y' z' t' d' : Obj hM X}

def V (x y) := O.le (O.value x) (O.value y)
def Coord (p q) := O.le (left p) (left q) ∧ O.le (right p) (right q)
def E (x y) := O.V x y ∧ Seq.Dom O.Coord (O.points x) (O.points y)
def Seen (x t d) := ∃ q, O.points x q ∧ O.le t (left q) ∧ O.le d (right q)

def AtMass (A : Obj hM X → Prop) (n : Num M) (z : Obj hM X) :=
  ∃ x, A x ∧ below (O.mass x) (succ n) ∧
    (z = O.value x ∨ ∃ q, O.points x q ∧ (z = left q ∨ z = right q))

def Local (A : Obj hM X → Prop) (F : Obj hM X) := ∀ i, A (row F i)

def Covers (A : Obj hM X → Prop) := ∀ F, Local A F →
  ∃ K : Gap.Pool hM X, Invariant K ∧ (∀ i, Seq.Bounded (K i)) ∧
    (∀ i x, K i x → O.step (row F i) x) ∧
    ∀ i j, O.V (row F i) (row F j) → Seq.Dom O.E (K i) (K j) → O.E (row F i) (row F j)

def Recovery (A : Obj hM X → Prop) :=
  ∀ F, Local A F → Well O.V (Images O.step F) → ¬Seq.Thin O.V F

structure Facts (A : Obj hM X → Prop) : Prop where
  defn : Query A
  closed : ∀ {x y}, A x → O.step x y → A y
  decr : ∀ {x y}, A x → O.step x y → below (O.mass y) (O.mass x)
  ne : ∀ {x y}, A x → O.step x y → O.V x y → ¬O.V y x
  cap : ∀ {x p}, A x → O.points x p → O.le (left p) (O.value x)
  finite : ∀ x, A x → Seq.Bounded (O.points x)
  bounded : ∀ n, Well O.le (O.AtMass A n)
  links : ∀ {x y}, A x → O.step x y → ∀ t d, O.le t (O.value x) →
    ((O.le t (O.value y) ∧ O.le d (O.value y)) ∨ O.Seen y t d) → O.Seen x t d
  range : ∀ {x y}, A x → O.step x y → ¬O.V y x → ¬O.Seen y (O.value x) (O.value y)
  covers : O.Covers A

theorem refl (x) : O.le x x := (O.total x x).elim id id
theorem cmp (x y) : O.V x y ∨ O.V y x := O.total _ _
theorem vt (a : O.V Y Z) (b : O.V Z B) : O.V Y B := O.tr a b
theorem vDef : Binary O.V := by
  intro _ _ _ _
  unfold V
  repeat' first | apply O.leDef | apply O.valDef | code_rule

theorem coordDef : Binary O.Coord := by
  intro _ _ _ _
  unfold Coord
  repeat' first | apply O.leDef | pair_rule

theorem eDef : Binary O.E := by
  intro _ _ _ _
  unfold E
  apply Scheme.and
  · apply O.vDef <;> code_solve
  apply Seq.domDef O.ptsDef O.coordDef <;> code_solve

theorem seenDef (t d : Obj hM X) : Query (fun x => O.Seen x t d) := by
  intro _ _
  unfold Seen
  repeat' first | apply O.ptsDef | apply O.leDef | pair_rule

end View
end Inner
#print axioms Inner.View.eDef
#print axioms Inner.View.seenDef

end IHMS2.Internal.Chart
