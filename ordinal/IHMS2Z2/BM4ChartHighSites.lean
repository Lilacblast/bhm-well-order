import IHMS2Z2.BM4ChartUnitTransfer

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

variable {a : Obj hM X}


open Inner.View (Local)
variable {F G : Obj hM X}


def One (h : Nat) (P : Obj hM X) (x : Num M) :=
  b.O.unitAt h (idOf P) x

def Peak (d : 0 < w) (h : Nat) (F Q : Obj hM X) :=
  ∃ i x, b.One (h+1) (row F i) x ∧ (b.registry d).Draw h (b.focus (row F i) x) Q

theorem oneDef (h : Nat) (t : SetExpr X U) (l : NumExpr X f) :
    Form X (fun v => b.One h (U v) (f v)) := by
  unfold One idOf
  apply Rel2.form (u:=fun v => read (left (U v))) (v:=f) (s:=b.O.unitAt h)
    (b.link.unitAt h) <;> repeat' pair_rule

theorem peakDef (d : 0 < w) (h : Nat) (F : Obj hM X) : Query (b.Peak d h F) := by
  intro _ _
  unfold Peak
  repeat' first | apply b.oneDef | apply (b.registry d).draw | apply b.focusDef | pair_rule

theorem peakLevel (a : b.Peak d h F P) : (b.registry d).Level h P := by
  obtain ⟨_,_,_,v⟩ := a
  exact v.1

theorem peakAvailable (l : h+1 ≤ w) (m : Local (b.Available d h) F)
    (a : b.Peak d h F P) : b.Available d h P := by
  obtain ⟨i,x,v,g,t⟩ := a
  exact b.availablePass (b.availableAt (x:=x) (m i) l v.1) l g.1 t

theorem baseOfReady (a : b.Prepared h P) : b.BaseNum h P :=
  (b.readyActive h _ a.2).1 _ (transfer (p:=K.ops.lt (K.ops.lit h) (K.ops.lit (h+1))) b.trueNat
    (b.link.lt.app (b.link.lit h) (b.link.lit (h+1))) (Nat.lt_succ_self h))

theorem peakRange (m : Local (b.Available d h) F) (a : b.Peak d h F P) :
    b.RangeOK d (h+1) (idOf P) ∧ b.Classified d (h+1) P := by
  obtain ⟨i,x,v,_,n,_,t⟩ := a
  rw [b.id_focus] at t
  exact ⟨b.readyRange d (h+1) _ x _ n (m i).1.2 v.2.1 v.1 t,
    b.readyClass d (h+1) _ x _ n (m i).1.2 v.2.1 v.1 t⟩

theorem peakClosed (l : h+1 ≤ w) (a : b.Peak d h F P)
    (s : b.ReturnStep d h P Q) : b.Peak d h F Q := by
  obtain ⟨i,x,v,_,t⟩ := a
  obtain ⟨_,y,f,g,r⟩ := s
  have u : b.Visit (h+1) (b.focus (row F i) x) y := by
    obtain ⟨n,_,z⟩ := t
    exact (b.visitMoves _ _ _ n _ z).mpr f.1
  have k := b.across (x:=y) l t u.2.1 r
  rw [b.refocus] at k
  rw [Visit,b.id_focus] at u
  exact ⟨i,y,b.unitVisit _ _ x y v u,g,k⟩

end Arithmetic.Board
#print axioms Arithmetic.Board.peakDef
#print axioms Arithmetic.Board.peakLevel
#print axioms Arithmetic.Board.peakAvailable
#print axioms Arithmetic.Board.baseOfReady
#print axioms Arithmetic.Board.peakRange
#print axioms Arithmetic.Board.peakClosed

end IHMS2.Internal.Chart
