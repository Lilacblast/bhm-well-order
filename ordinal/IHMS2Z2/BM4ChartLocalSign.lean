import IHMS2Z2.BM4ChartWordWitness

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

variable (d : 0 < w)

theorem lineLT (h : Nat) (p q : Num M) :
    (lex (localOrder hM X)).Lt (b.line d h p) (b.line d h q) ↔ b.strict d h p q := by
  rw [splitLt]
  simp only [agree,b.lineLen,b.lineItem,b.glyphTie,b.glyphLT]
  rfl

theorem lineLE (h : Nat) (p q : Num M) :
    (lex (localOrder hM X)).le (b.line d h p) (b.line d h q) ↔ ¬b.strict d h q p := by
  rw [←b.lineLT,Scale.Lt]
  exact ⟨fun a c => c a,Classical.byContradiction⟩

noncomputable def print (h : Nat) (P : Obj hM X) (p : Num M) :=
  Tape.printWord P (b.line d h p)

theorem printDef (h : Nat) (a : SetExpr X U) (u : NumExpr X f) :
    SetExpr X (fun v => b.print d h (U v) (f v)) := by
  unfold print
  apply Tape.printDef a
  exact b.lineDef d h u

theorem printLE {h : Nat} (e : Tape.Prefix P R) (c : Tape.Prefix Q R) (g : Tape.Good R)
    (s : Tape.Typed P (b.line d h p)) (t : Tape.Typed Q (b.line d h q)) :
    (lex (order hM X)).le (b.print d h P p) (b.print d h Q q) ↔ ¬b.strict d h q p :=
  (Tape.reflect e c g s t).trans (b.lineLE d h p q)

end Arithmetic.Board
#print axioms Arithmetic.Board.lineLT
#print axioms Arithmetic.Board.printLE

end IHMS2.Internal.Chart
