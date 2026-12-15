import IHMS2Z2.BM4ChartDirectChildren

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

open OP Machine Inner Mirror
open Inner.Word Inner.Letter
namespace Arithmetic.Board
variable {X : Real M} {K : Tables} {w : Nat} (b : Board (model hM X) K w)
variable {i j k l n m x y z p q : Num M}
variable {f g : OrdType hM → Num M} {U V : OrdType hM → Obj hM X}
variable {P Q R A B : Obj hM X}

variable {h u : Nat} {D E Y Z : Obj hM X}


variable {d : 0 < w}

def Kid (h : Nat) (P : Obj hM X) (x : Num M) := b.O.kid h (idOf P) x

def Child (d : 0 < w) (h : Nat) (P Q : Obj hM X) :=
  ∃ x, b.Kid (h+1) P x ∧ (b.registry d).Draw h (b.focus P x) Q

theorem kidDef (h : Nat) (t : SetExpr X U) (l : NumExpr X f) :
    Form X (fun v => b.Kid h (U v) (f v)) := by
  unfold Kid idOf
  apply Rel2.form (u := fun t => read (left (U t))) (v:=f) (s:=b.O.kid h)
    (b.link.kid h) <;> repeat' pair_rule

theorem childDef (d : 0 < w) (h : Nat) : Binary (b.Child d h) := by
  intro _ _ _ _
  unfold Child
  repeat' first | apply b.kidDef | apply (b.registry d).draw | apply b.focusDef | pair_rule

theorem kidExit (v : b.Kid h P x) : b.IsExit h P x :=
  ⟨v.2.1,v.1.2.2,v.1.2.1,fun y m l u => (v.2.2 y m l u).elim⟩

theorem childShorter (g : (b.registry d).Level h P) (u : b.Child d h P Q) :
    below (b.O.mass (idOf Q)) (b.O.mass (idOf P)) := by
  obtain ⟨_,t,_,r⟩ := u
  exact (b.shorter g.1 t.1 t.2.1 r).1

theorem childActual (l : h+1 ≤ w) (g : b.Actual d h P) (u : b.Child d h P Q) :
    b.Actual d h Q := by
  obtain ⟨_,t,r⟩ := u
  exact b.actualClosed l g t.1 r

variable {points step : Obj hM X → Obj hM X → Prop}
variable (a : Binary points) (z : Binary step)

noncomputable def observations (d : 0 < w) (a : Binary points) (z : Binary step) :
    Inner.View hM X where
  le := (lex (order hM X)).le
  leDef := (lex (order hM X)).defn
  total := (lex (order hM X)).total
  tr := (lex (order hM X)).tr
  value := b.value d
  valDef := b.valueDef d
  points := points
  ptsDef := a
  mass P := b.O.mass (idOf P)
  massDef := by
    intro _ _
    unfold Ops.mass Ops.span Ops.root Ops.layout idOf
    repeat' board_rule b
  step := step
  stepDef := z

noncomputable def layer (d : 0 < w) (h : Nat) (a : Binary points) (z : Binary step) :
    Inner.Layer hM X where
  obs := b.observations d a z
  colors := b.shade d (h+1)
  domain := (b.registry d).Level h
  actual := b.Actual d h
  inside := fun g => g.1
  actDef := b.actualDef d h
  drops := b.shadeDrops d (h+1) _
  child := b.Child d h
  childDef := b.childDef d h
  exit := (b.registry d).Family h

end Arithmetic.Board
#print axioms Arithmetic.Board.childDef
#print axioms Arithmetic.Board.childShorter
#print axioms Arithmetic.Board.childActual
#print axioms Arithmetic.Board.layer

end IHMS2.Internal.Chart
