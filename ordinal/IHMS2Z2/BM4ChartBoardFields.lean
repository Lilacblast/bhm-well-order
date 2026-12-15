import IHMS2Z2.BM4ChartLocalAlphabet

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

noncomputable def glyph (x : Num M) : Obj hM X :=
  field (b.ops.category x) (token hM X (b.ops.index x)) (b.ops.payload x)

theorem glyphDef (u : NumExpr X f) : SetExpr X (fun v => b.glyph (f v)) := by
  unfold glyph field Ops.category Ops.index Ops.payload
  repeat' first | apply Unary.expr b.link.one | apply Unary.expr b.link.two | pair_rule

theorem glyphLT (x y : Num M) :
    (localOrder hM X).Lt (b.glyph x) (b.glyph y) ↔ b.ops.prior x y := by
  rw [localLT]
  simp only [glyph,index,kind_field,name_field,payload_field,read_token]
  rfl

theorem glyphTie (x y : Num M) :
    (localOrder hM X).Tie (b.glyph x) (b.glyph y) ↔ x = y := by
  constructor
  · rintro ⟨a,c⟩
    rw [localOrder,describe] at a c
    have d := a.2 c.1
    have e := c.2 a.1
    have u := (eqLE hM ..).mp ⟨a.1,c.1⟩
    have v : index (b.glyph x) = index (b.glyph y) := (eqLE hM ..).mp ⟨d.1,e.1⟩
    have t := (eqLE hM ..).mp ⟨d.2 e.1,e.2 d.1⟩
    simp only [glyph,index,kind_field,name_field,payload_field,read_token] at u v t
    exact (b.fields).mpr ⟨u,v,t⟩
  rintro rfl
  exact ⟨(localOrder hM X).refl _,(localOrder hM X).refl _⟩

theorem ofSym (a : Nat) (i j : Num M) :
    b.glyph (b.ops.sym a i j) = field (M:=M) (b.ops.lit a) (token hM X i) j := by
  simp only [glyph,Ops.sym,Ops.category,Ops.index,Ops.payload,b.fstJoin,b.sndJoin]

end Arithmetic.Board
#print axioms Arithmetic.Board.glyphDef
#print axioms Arithmetic.Board.glyphLT
#print axioms Arithmetic.Board.glyphTie

end IHMS2.Internal.Chart
