import IHMS2Z2.BM4ChartGapCells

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

namespace Gap
variable (D : Gap hM X)
variable {A B C F Y Z : Obj hM X}

abbrev Pool (hM : Theory.Models M Z2) (X : Real M) := Num M → Obj hM X → Prop

def Bad (F : Obj hM X) := ∀ i j, below i j → ¬D.E (row F i) (row F j)

def Desc (F : Obj hM X) := ∀ i j, below i j → ¬D.V (row F i) (row F j)

def Big (P : Pool hM X) := ∃ F, D.Bad F ∧ ∀ n, ∃ i, P i (row F n)

def After (P : Pool hM X) (i : Num M) (x : Obj hM X) : Pool hM X :=
  fun j y => P j y ∧ below i j ∧ ¬D.E x y

def Elig (P : Pool hM X) (i : Num M) (x : Obj hM X) :=
  P i x ∧ D.Big (D.After P i x)

def Least (P : Pool hM X) (i : Num M) (x : Obj hM X) :=
  D.Elig P i x ∧ ∀ j y, D.Elig P j y → D.V x y

def Offers (R : Obj hM X) : Pool hM X := fun i => D.allow (row R i)

structure Origins (O : Pool hM X) : Prop where
  defn : Invariant O
  closed : ∀ {i x y}, O i x → D.G x y → O i y
  small : ∀ i F, (∀ j, O i (row F j)) → ¬ D.Bad F

def StepBad := ∀ F, D.Bad F → D.Big (fun i => D.G (row F i))

def Family (P : OrdType hM → Pool hM X) :=
  ∀ {i : OrdType hM → OrdType hM} {f : OrdType hM → Num M} {U : OrdType hM → Obj hM X},
    Var X i → NumExpr X f → SetExpr X U → Form X (fun v => P (i v) (f v) (U v))

variable {O P Q : Pool hM X}

theorem badDef : Query D.Bad := by
  intro U d
  unfold Bad
  repeat' first | apply D.eDef | code_rule

theorem offersDef (R : Obj hM X) : Invariant (D.Offers R) := by
  intro f U a b
  unfold Offers
  repeat' first | apply D.allowDef | code_rule

theorem afterDef (d : Invariant P) (i : Num M) (x : Obj hM X) :
    Invariant (D.After P i x) := by
  intro f U a b
  unfold After
  repeat' first | apply d | apply D.eDef | code_rule

theorem bigDef {p : OrdType hM → Pool hM X} (d : Family p) :
    Form X (fun v => D.Big (p v)) := by
  unfold Big
  apply Form.exS
  apply Scheme.and
  · apply D.badDef
    code_solve
  apply Form.allN
  apply Form.exN
  apply d (input X).fst.fst.fst <;> code_solve

theorem eligDef (d : Invariant P) : Invariant (D.Elig P) := by
  intro f U a b
  unfold Elig
  apply Scheme.and (d a b)
  apply D.bigDef
  intro i g V s u t
  unfold After
  exact (d u t).and ((NumExpr.lt (f := fun v => f (i v)) (NumExpr.pull (f := f) a s) u).and
    (D.eDef (U := fun v => U (i v)) (SetExpr.pull (U := U) b s) t).not)

theorem leastDef (d : Invariant P) : Invariant (D.Least P) := by
  intro f U a b
  unfold Least
  repeat' first | apply D.eligDef d | apply D.vDef | code_rule

theorem badSub (b : D.Bad R) (a : Inc A) (e : ∀ i, row S i = row R (get A i)) :
    D.Bad S := by
  intro i j l
  rw [e,e]
  exact b _ _ (a i j l)

theorem bigMono (l : ∀ i x, P i x → Q i x) (b : D.Big P) : D.Big Q := by
  obtain ⟨F,s,r⟩ := b
  refine ⟨F,s,fun i => ?_⟩
  obtain ⟨k,t⟩ := r i
  exact ⟨k,l _ _ t⟩

theorem eligMono (l : ∀ i x, P i x → Q i x) (b : D.Elig P n R) : D.Elig Q n R :=
  ⟨l _ _ b.1,D.bigMono (fun _ _ v => ⟨l _ _ v.1,v.2⟩) b.2⟩

theorem pull (a : D.limits.Across R S) : ∀ i x, D.Offers S i x → D.Offers R i x :=
  fun i _ t => D.retain (a i) t

end Gap
end Inner
#print axioms Inner.Gap.eligDef
#print axioms Inner.Gap.leastDef

end IHMS2.Internal.Chart
