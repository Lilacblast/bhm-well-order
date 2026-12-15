import IHMS2Z2.BM4ChartHistoryBoard
import IHMS2Z2.BM4ChartBoardReader
import BHM.BroadStep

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


open BHM.Engine IHMS2.Columns IHMS2.History
open IHMS2.Copies IHMS2.Marked IHMS2.Field IHMS2.Field.Letter
namespace Input
variable {w i k j x p q : Nat}

theorem strip (d : 0 < w)
    (t : nativeTables.ops.startSheet (width w) (field w) i p)
    (l : nativeTables.ops.lift 0 p q) :
    nativeTables.text w 0 q = ribbon (ordinary (rows (first w i))) w (first w i).length := by
  obtain ⟨a,b,c⟩ := exactRoot t l
  unfold Tables.text Ops.mass
  rw [a,b]
  apply sameRun
  intro k _ h
  have e := (Nat.div_lt_iff_lt_mul d).mpr (show k < width w i * w by simpa using h)
  simp [strand,code,ordinary,c _ _ e]

theorem padded (w i) : Padded (ordinary (rows (first w i))) w :=
  basePad (IHMS2.History.bound w i)

theorem compareRoot {s r : Nat} (d : 0 < w)
    (t : nativeTables.ops.startSheet (width w) (field w) i p)
    (l : nativeTables.ops.lift 0 p q)
    (u : nativeTables.ops.startSheet (width w) (field w) j s)
    (v : nativeTables.ops.lift 0 s r) :
    Lex (nativeTables.text w 0 q) (nativeTables.text w 0 r) ↔ Lead w i j := by
  rw [strip d t l,strip d u v,ribbonOrder d (padded w i) (padded w j),ordinaryDict,
    rowsCols,rowsCols]
  rfl
end Input

end Arithmetic
#print axioms Arithmetic.Input.strip
#print axioms Arithmetic.Input.compareRoot

end IHMS2.Internal.Chart
