import IHMS2Z2.BM4ChartRuleTransfer
import IHMS2Z2.BM4ChartPrimrecGraphs

namespace IHMS2.Internal.Chart

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4
open DiagramFormula (N S NT ST)
open Z2BM4.DiagramColumns (Num Real member column below pair zero succ)
open Z2BM4.DiagramPairing (below_trans below_irrefl below_trichotomy)
variable {M : Structure.{0,0,0,0} sig} {B F G : SortContext sig} {s t : sig.SortSymbol}

open DiagramFormula (numberQuantifiers)
namespace Mirror
variable {x y z : Val fullModel B → Nat} {a b c : Val M B → Num M}
variable {p q : Val fullModel B → Prop} {u w : Val M B → Prop}

open FiniteRules

def readList (c i : Nat) := History.lookup (Nat.pair c i)
def bitAt (c i : Nat) := readList c i = 1

theorem listCode : Codes bitAt := by
  classical
  intro p b
  obtain ⟨c,k⟩ := History.storePrefix (fun i => if p i then 1 else 0) b
  refine ⟨c,fun i d => ?_⟩
  unfold bitAt readList
  rw [k _ (Nat.le_of_lt d)]
  simp

theorem listFn (h : TrueArithmetic M) :
    ∃ f, BinaryFn (M := M) readList f := by
  apply binary h
  have k : Primrec History.lookup := Primrec.nat_iff.mpr History.lookupPR
  exact k.comp (Primrec₂.natPair.comp Primrec.fst Primrec.snd)

theorem bitLaw (h : TrueArithmetic M) :
    ∃ b, Rel2 (M := M) bitAt b := by
  obtain ⟨f,d⟩ := listFn h
  refine ⟨fun c i => f c i = numeral M 1,?_⟩
  intro B x y a b t u
  exact d t u (Twin.lit 1)

end Mirror
#print axioms Mirror.listCode
#print axioms Mirror.bitLaw

end IHMS2.Internal.Chart
