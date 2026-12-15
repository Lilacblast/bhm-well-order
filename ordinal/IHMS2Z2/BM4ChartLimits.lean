import IHMS2Z2.BM4ChartArithmeticTransfer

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

abbrev Obj (hM : Theory.Models M Z2) (X : Real M) := SetOf hM X

def Weight (f : SetOf hM X → Num M) :=
  ∀ {U : OrdType hM → SetOf hM X}, SetExpr X U → NumExpr X (fun v => f (U v))

structure Limits (hM : Theory.Models M Z2) (X : Real M) where
  rank : SetOf hM X → Num M
  keep : SetOf hM X → SetOf hM X → Prop
  opened : SetOf hM X → Prop
  rankDef : Weight rank
  keepDef : Binary keep
  openDef : Query opened
  refl : ∀ U, keep U U
  trans : ∀ {U V W}, keep U V → keep V W → keep U W
  drop : ∀ {U V}, keep U V → U ≠ V → below (rank V) (rank U)

namespace Limits
variable (D : Limits hM X)

def Across (R S : SetOf hM X) := ∀ i, D.keep (row R i) (row S i)

def Pivot (R S : SetOf hM X) (n : Num M) :=
  (∀ i, below i n → row R i = row S i) ∧ row R n ≠ row S n ∧ D.opened (row S n)

def Improves (R S : SetOf hM X) := D.Across R S ∧ ∃ n, D.Pivot R S n

theorem improvesDef : Binary D.Improves := by
  intro U V a b
  have u : SetExpr X (fun x => U (fst x)) := SetExpr.pull (U := U) a (input X).fst
  have v : SetExpr X (fun x => V (fst x)) := SetExpr.pull (U := V) b (input X).fst
  have w : SetExpr X (fun x => U (fst (fst x))) := SetExpr.pull (U := U) a (input X).fst.fst
  have z : SetExpr X (fun x => V (fst (fst x))) := SetExpr.pull (U := V) b (input X).fst.fst
  unfold Improves Across Pivot Ne
  repeat' first | apply D.keepDef | apply D.openDef | inner_rule

theorem strict (k : D.keep R S) (l : D.keep S T) (d : S ≠ T) : R ≠ T := by
  intro e
  subst T
  have u := D.drop l d
  exact below_irrefl hM _ (below_trans hM u (D.drop k (Ne.symm d)))

theorem chain (a : D.Improves R S) (b : D.Improves S T) : D.Improves R T := by
  refine ⟨fun i => D.trans (a.1 i) (b.1 i),?_⟩
  obtain ⟨k,r,e,u⟩ := a.2
  obtain ⟨j,s,f,v⟩ := b.2
  rcases below_trichotomy hM k j with l|w|l
  · refine ⟨k,fun i h => (r i h).trans (s i (below_trans hM h l)),?_,?_⟩
    · rw [←s k l];exact e
    · rw [←s k l];exact u
  · subst k
    exact ⟨j,fun i h => (r i h).trans (s i h),D.strict (a.1 j) (b.1 j) f,v⟩
  · exact ⟨j,fun i h => (r i (below_trans hM h l)).trans (s i h),D.strict (a.1 j) (b.1 j) f,v⟩

def Cheap (good : SetOf hM X → Prop) (i : Num M) (R S : SetOf hM X) :=
  good S ∧ D.Improves R S ∧
  ∀ T, good T → D.Improves R T → ¬below (D.rank (row T i)) (D.rank (row S i))

variable {good : SetOf hM X → Prop}

theorem cheapDef (d : Query good) : Transition (D.Cheap good) := by
  intro f U V a b c
  have u : SetExpr X (fun x => U (fst x)) := SetExpr.pull (U := U) b (input X).fst
  have v : SetExpr X (fun x => V (fst x)) := SetExpr.pull (U := V) c (input X).fst
  have w : NumExpr X (fun x => f (fst x)) := NumExpr.pull (f := f) a (input X).fst
  unfold Cheap
  repeat' first | apply D.improvesDef | apply D.rankDef | apply d | inner_rule

end Limits
end Inner

#print axioms Inner.Limits.chain
#print axioms Inner.Limits.cheapDef

end IHMS2.Internal.Chart
