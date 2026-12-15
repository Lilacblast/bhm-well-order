import IHMS2Z2.BM4ChartArithmeticLanguage
import IHMS2Z2.BM4ChartFiniteTables

namespace IHMS2.Internal.Chart

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4
open DiagramFormula (N S NT ST)
open Z2BM4.DiagramColumns (Num Real member column below pair zero succ)
open Z2BM4.DiagramPairing (below_trans below_irrefl below_trichotomy)
variable {M : Structure.{0,0,0,0} sig} {B F G : SortContext sig} {s t : sig.SortSymbol}

namespace Arithmetic
open Mirror FiniteRules
variable {D : Type}

def natOps : Ops Nat :=
  ⟨id,(· < ·),(· + ·),(· * ·),Nat.succ,Nat.pair,fun i => i.unpair.1,fun i => i.unpair.2,
    readList⟩

theorem standardNat : standard natOps := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem tableCodes : Codes natOps.bit := listCode

theorem getOps (t : TrueArithmetic M) :
    ∃ j l r k, Bridge natOps (Arith M j l r k) := by
  obtain ⟨j,p⟩ := binary t (f := Nat.pair) Primrec₂.natPair
  obtain ⟨l,u⟩ := unary t (f := fun i => i.unpair.1) (Primrec.fst.comp Primrec.unpair)
  obtain ⟨r,v⟩ := unary t (f := fun i => i.unpair.2) (Primrec.snd.comp Primrec.unpair)
  obtain ⟨k,c⟩ := listFn t
  exact ⟨j,l,r,k,bridge standardNat p u v c⟩

end Arithmetic
#print axioms Arithmetic.getOps
#print axioms Arithmetic.tableCodes

end IHMS2.Internal.Chart
