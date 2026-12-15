import IHMS2Z2.BM4ChartReturnMeaning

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

def Visit (h : Nat) (P : Obj hM X) (x : Num M) := b.O.revisit h (idOf P) x

def Prior (h : Nat) (P : Obj hM X) (y x : Num M) := b.O.earlierAt h (idOf P) y x

def Entry (h : Nat) (P : Obj hM X) (x : Num M) := b.O.firstReturn h (idOf P) x

def ReturnStep (d : 0 < w) (h : Nat) (P Q : Obj hM X) :=
  (b.registry d).Level h P ∧
    ∃ x, b.Entry (h+1) P x ∧ (b.registry d).Draw h (b.focus P x) Q

theorem visitDef (h : Nat) (t : SetExpr X U) (l : NumExpr X f) :
    Form X (fun v => b.Visit h (U v) (f v)) := by
  unfold Visit idOf
  apply Rel2.form (u:=fun v => read (left (U v))) (v:=f) (s:=b.O.revisit h)
    (b.link.revisit h) <;> repeat' pair_rule

theorem priorDef (h : Nat) (t : SetExpr X U) (l : NumExpr X f) (k : NumExpr X g) :
    Form X (fun v => b.Prior h (U v) (f v) (g v)) := by
  unfold Prior idOf
  apply Rel3.form (u:=fun v => read (left (U v))) (v:=f) (w:=g) (s:=b.O.earlierAt h)
    (b.link.earlierAt h) <;> repeat' pair_rule

theorem entryDef (h : Nat) (t : SetExpr X U) (l : NumExpr X f) :
    Form X (fun v => b.Entry h (U v) (f v)) := by
  unfold Entry idOf
  apply Rel2.form (u:=fun v => read (left (U v))) (v:=f) (s:=b.O.firstReturn h)
    (b.link.firstReturn h) <;> repeat' pair_rule

theorem returnDef (d : 0 < w) (h : Nat) : Binary (b.ReturnStep d h) := by
  intro _ _ _ _
  unfold ReturnStep
  repeat' first | apply (b.registry d).levelDef | apply b.entryDef |
    apply (b.registry d).draw | apply b.focusDef | pair_rule

theorem returnShorter (u : b.ReturnStep d h P Q) :
    below (b.O.mass (idOf Q)) (b.O.mass (idOf P)) ∧
    below (b.O.length w (idOf Q)) (b.O.length w (idOf P)) := by
  obtain ⟨g,x,t,_,a⟩ := u
  exact b.shorter (x:=x) (h:=h+1) g.1 t.1.2.1 t.1.1 a

theorem returnActual (l : h+1 ≤ w) (g : b.Actual d h P) (u : b.ReturnStep d h P Q) :
    b.Actual d h Q := by
  obtain ⟨_,x,t,r⟩ := u
  exact b.actualClosed (x:=x) l g t.1.2.1 r

theorem lastEntry : ∀ p x, b.ok (b.O.geo w p) → b.O.kid w p x → b.O.firstReturn w p x := by
  have a : ∀ p x, b.code (K.ops.geo w p) → K.ops.kid w p x → K.ops.firstReturn w p x :=
    fun p _ u => K.finalEntry (b.geom w p u)
  have e := b.link
  refine transfer b.trueNat ?_ a
  apply Law.all
  apply Law.all
  apply Law.imp (b.proof.app (e.node 2 w Value.top.up))
  exact (e.kid w Twin.top.up Twin.top).imp (e.firstReturn w Twin.top.up Twin.top)

theorem lastStep (l : h+1 = w) (g : (b.registry d).Level h P) (k : b.Child d h P Q) :
    b.ReturnStep d h P Q := by
  obtain ⟨x,u,r⟩ := k
  refine ⟨g,x,?_,r⟩
  subst w
  exact b.lastEntry _ _ g.1.2 u

end Arithmetic.Board
#print axioms Arithmetic.Board.returnDef
#print axioms Arithmetic.Board.returnShorter
#print axioms Arithmetic.Board.returnActual
#print axioms Arithmetic.Board.lastStep

end IHMS2.Internal.Chart
