import IHMS2Z2.BM4ChartFiniteChoice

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

open Boundary
local notation "Ω" => lex (order hM X)

def Portion (h : Nat) (P : Obj hM X) (y x : Num M) :=
  x = b.O.root (idOf P) ∨ x = y ∨ b.Prior h P y x

theorem portionDef (h) (t : SetExpr X U) (s : NumExpr X f) (a : NumExpr X g) :
    Form X (fun v => b.Portion h (U v) (f v) (g v)) := by
  unfold Portion Ops.root idOf
  repeat' first | apply b.priorDef | board_rule b

theorem onLimit (p : Num M) (u : b.O.On p h x y) : below x y ∨ x = y := by
  induction h with
  | zero => exact u
  | succ h ih => exact ih u.1

theorem selfOn (p : Num M) (h) (x) : b.O.On p h x x := by
  induction h with
  | zero => exact Or.inr rfl
  | succ h ih =>
    refine ⟨ih,?_⟩
    intro y t l
    rcases b.onLimit _ t with m|rfl
    · exact (below_irrefl hM x (below_trans hM l m)).elim
    exact (below_irrefl hM _ l).elim

theorem portionSite (v : b.Visit h P y) (s : b.Portion h P y x) :
    b.OnSite h P x := by
  rcases s with e|e|q
  · rw [e]
    exact ⟨v.2.1.1,b.selfOn _ _ _,below_trans hM v.1 v.2.1.2.2⟩
  · exact e.symm ▸ v.2.1
  exact q.1.2.1

noncomputable def atCol (d : 0 < w) (h : Nat) (P : Obj hM X) (x : Num M) :=
  b.page d h (b.focus P x)

theorem colDef (d : 0 < w) (h) (t : SetExpr X U) (s : NumExpr X f) :
    SetExpr X (fun v => b.atCol d h (U v) (f v)) := by
  unfold atCol
  apply b.pageDef
  exact b.focusDef t s

def Occurs (d : 0 < w) (h : Nat) (P : Obj hM X) (y : Num M) (Z : Obj hM X) :=
  ∃ x, b.Portion h P y x ∧ b.atCol d h P x = Z

theorem occursDef (d : 0 < w) (h) (t : SetExpr X U) (s : NumExpr X f) (a : SetExpr X V) :
    Form X (fun v => b.Occurs d h (U v) (f v) (V v)) := by
  unfold Occurs
  repeat' first | apply b.portionDef | apply b.colDef | code_rule

theorem occursBounded (d : 0 < w) (v : b.Visit h P y) :
    Seq.Bounded (b.Occurs d h P y) := by
  apply Seq.finiteMap (P:=fun i z => b.atCol d h P i = z) _ _
    (b.O.width (idOf P))
  · rintro z ⟨i,a,e⟩
    exact ⟨i,(b.portionSite v a).2.2,e⟩
  · intro _ _ _ _
    repeat' first | apply b.colDef | code_rule
  exact fun _ _ _ e f => e.symm.trans f

end Arithmetic.Board
#print axioms Arithmetic.Board.portionSite
#print axioms Arithmetic.Board.colDef
#print axioms Arithmetic.Board.occursDef
#print axioms Arithmetic.Board.occursBounded

end IHMS2.Internal.Chart
