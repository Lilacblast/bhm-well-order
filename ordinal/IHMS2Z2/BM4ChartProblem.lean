import IHMS2Z2.BM4ChartCouples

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

structure Problem (hM : Theory.Models M Z2) (X : Real M) where
  E : Obj hM X → Obj hM X → Prop
  V : Obj hM X → Obj hM X → Prop
  mass : Obj hM X → Num M
  step : Obj hM X → Obj hM X → Prop
  eDef : Binary E
  vDef : Binary V
  massDef : Weight mass
  stepDef : Binary step
  total : ∀ x y, V x y ∨ V y x
  trans : ∀ {x y z}, V x y → V y z → V x z
  sound : ∀ {x y}, E x y → V x y
  decr : ∀ {x y}, step x y → below (mass y) (mass x)

namespace Problem
variable (P : Problem hM X)
variable {A B C D J Y Z : Obj hM X}

def Cut (x z t : Obj hM X) := P.V x t ∨ P.V z t
def Before (x z : Obj hM X) := Path P.step (P.Cut x z) x z
def Via (x f z : Obj hM X) := P.step x f ∧
  (f = z ∨ P.Cut x z f ∧ Path P.step (P.Cut x z) f z)
def Reach (x z : Obj hM X) := x = z ∨ Path P.step (fun _ => True) x z

def Absorption := ∀ {v x z}, P.E v z → P.Before x z → P.V v x → P.E v x
def Bad (F : Obj hM X) := ∀ i j, below i j → ¬P.E (row F i) (row F j)
def Desc (F : Obj hM X) := ∀ i j, below i j → ¬P.V (row F i) (row F j)
def Small := ∀ x F, (∀ i, P.Reach x (row F i)) → ¬P.Bad F
def Images := ∀ F, P.Bad F → ∃ G, P.Bad G ∧ ∀ j, ∃ i, P.step (row F i) (row G j)
def ChoiceOfStep := ∀ F, P.Desc F → ∃ A G : Obj hM X, Inc A ∧ P.Desc G ∧
  (∀ i, P.step (row F (get A i)) (row G i)) ∧
  (∀ i j z, below i j → P.Via (row F (get A j)) (row G j) z → ¬P.E (row F (get A i)) z)

theorem cutDef (A B : Obj hM X) : Query (P.Cut A B) := by
  intro _ _
  unfold Cut
  repeat' first | apply P.vDef | code_rule

theorem beforeDef : Binary P.Before := by
  intro U V a b
  unfold Before Path Cut
  repeat' first | apply P.stepDef | apply P.vDef | code_rule

theorem reachDef : Binary P.Reach := by
  intro U V a b
  unfold Reach Path
  repeat' first | apply P.stepDef | code_rule

theorem viaDef (a : SetExpr X U) (b : SetExpr X V) (c : SetExpr X W) :
    Form X (fun v => P.Via (U v) (V v) (W v)) := by
  unfold Via Cut Path
  repeat' first | apply P.stepDef | apply P.vDef | code_rule

theorem combine (v : P.V A B) (b : P.Before B C)
    (a : Path P.step (P.Cut A B) J B) : Path P.step (P.Cut A C) J C := by
  have w : Path P.step (P.Cut A C) J B :=
    a.map (fun _ t => Or.inl (t.elim id (P.trans v)))
  exact w.append (Or.inl v) (b.map (fun _ t => t.imp_left (P.trans v)))
    P.stepDef (P.cutDef A C)

theorem viaBefore (a : P.Via A J B) : P.Before A B := by
  rcases a with ⟨r,e|⟨c,b⟩⟩
  · subst J; exact Path.one r
  exact (Path.one r).append c b P.stepDef (P.cutDef A B)

theorem viaDown (a : P.Via A J B) (v : P.V A B) (b : P.Before B C) :
    P.Via A J C := by
  rcases a with ⟨r,e|⟨c,w⟩⟩
  · subst J
    exact ⟨r,.inr ⟨.inl v,b.map (fun _ t => t.imp_left (P.trans v))⟩⟩
  exact ⟨r,.inr ⟨.inl (c.elim id (P.trans v)),P.combine v b w⟩⟩

end Problem
end Inner
#print axioms Inner.Problem.beforeDef
#print axioms Inner.Problem.viaDown

end IHMS2.Internal.Chart
