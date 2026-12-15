import IHMS2Z2.BM4ChartPoolFamilies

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
variable {O P Q : Pool hM X}

def Located (P : Pool hM X) (R : Obj hM X) :=
  ∀ i, row R i ≠ D.vacant → P i (D.val (row R i))

def Separated (R : Obj hM X) :=
  ∀ i j, below i j → row R i ≠ D.vacant → row R j ≠ D.vacant →
    ¬D.E (D.val (row R i)) (D.val (row R j))

def Safe (R : Obj hM X) :=
  ∀ i j z, below i j → row R i ≠ D.vacant → D.Offers R j z → ¬D.E (D.val (row R i)) z

def Live (R : Obj hM X) := D.Big (D.Offers R)

def First (R : Obj hM X) (k : Num M) :=
  D.Open (row R k) ∧ ∀ i, below i k → row R i = D.vacant

structure Good (O : Pool hM X) (R : Obj hM X) : Prop where
  src : D.Located O R
  bad : D.Separated R
  safe : D.Safe R
  bound : D.Bound (D.Offers R) R
  live : D.Live R

structure Piece (P : Pool hM X) (R : Obj hM X) (k : Num M) : Prop where
  src : D.Located (D.Elig P) R
  bad : D.Separated R
  safe : D.Safe R
  bound : D.Bound (D.Meet P R) R
  live : D.Live R
  first : D.First R k

def Solved (P : Pool hM X) := ∃ R k, D.Piece P R k

theorem separatedDef : Query D.Separated := by
  intro U a
  unfold Separated Ne
  repeat' first | apply D.eDef | apply D.valDef | code_rule

theorem safeDef : Query D.Safe := by
  intro U a
  unfold Safe Offers Ne
  repeat' first | apply D.eDef | apply D.valDef | apply D.allowDef | code_rule

theorem liveDef : Query D.Live := by
  intro U a
  exact D.bigDef (p := fun v => D.Offers (U v)) (D.offersFamily a)

theorem firstDef (u : SetExpr X U) (a : NumExpr X f) :
    Form X (fun v => D.First (U v) (f v)) := by
  unfold First
  repeat' first | apply D.openDef | code_rule

theorem goodDef (d : Invariant O) : Query (D.Good O) := by
  intro U a
  have c : Form X (fun v => D.Located O (U v)) := by
    unfold Located Ne
    repeat' first | apply d | apply D.valDef | code_rule
  have b := D.boundFamily (p := fun v => D.Offers (U v)) (D.offersFamily a) a
  apply (c.and ((D.separatedDef a).and ((D.safeDef a).and (b.and (D.liveDef a))))).congr
  intro v
  exact ⟨fun ⟨l,e,s,r,t⟩ => ⟨l,e,s,r,t⟩,fun w => ⟨w.src,w.bad,w.safe,w.bound,w.live⟩⟩

variable {p : OrdType hM → Pool hM X}

theorem pieceFamily (d : Family p) (a : SetExpr X U) (b : NumExpr X f) :
    Form X (fun v => D.Piece (p v) (U v) (f v)) := by
  have c : Form X (fun v => D.Located (D.Elig (p v)) (U v)) := by
    unfold Located Ne
    apply Form.allN
    apply Scheme.imp
    · code_solve
    apply D.eligFamily (p := fun v => p (fst v)) (Family.pull d (input X).fst)
      <;> repeat' first | apply D.valDef | code_rule
  have w := D.boundFamily (p := fun v => D.Meet (p v) (U v)) (D.meetFamily d a) a
  apply (c.and ((D.separatedDef a).and ((D.safeDef a).and (w.and
    ((D.liveDef a).and (D.firstDef a b)))))).congr
  intro v
  exact ⟨fun ⟨l,e,s,r,t,k⟩ => ⟨l,e,s,r,t,k⟩,
    fun h => ⟨h.src,h.bad,h.safe,h.bound,h.live,h.first⟩⟩

theorem solvedFamily (d : Family p) : Form X (fun v => D.Solved (p v)) := by
  unfold Solved
  apply Form.exS
  apply Form.exN
  apply D.pieceFamily (p := fun v => p (fst (fst v))) (Family.pull d (input X).fst.fst)
    <;> code_solve

end Gap
end Inner
#print axioms Inner.Gap.goodDef
#print axioms Inner.Gap.solvedFamily

end IHMS2.Internal.Chart
