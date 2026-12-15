import IHMS2Z2.BM4ChartSeedExistence
import IHMS2Z2.BM4ChartNativeTables
import IHMS2Z2.BM4HistoryCode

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

def first (w i : Nat) := matrix w i
def width (w i : Nat) := (first w i).length
def field (w i j : Nat) := rows (first w i) j.unpair.1 j.unpair.2

theorem widthPR (w) : Primrec (width w) := by
  refine (Primrec.list_length.comp (topPack w)).of_eq ?_
  intro i
  simp [pack,width,first]

theorem readCell (d : Data) (i j : Nat) :
    unpad (d[i]?.getD []) j = rows (BHM.Engine.read d) j i := by
  simp only [rows,BHM.Engine.read,List.getElem?_map]
  cases d[i]? <;> rfl

theorem fieldPR (w) : Primrec₂ (field w) := by
  have t : Primrec (fun p : Nat × Nat =>
      (pack w (first w p.1))[p.2.unpair.2]?.getD []) :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp ((topPack w).comp Primrec.fst)
      (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))) (Primrec.const [])
  refine (Primrec.option_getD.comp (Primrec.list_getElem?.comp t
    (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))) (Primrec.const 0)).of_eq ?_
  rintro ⟨i,j⟩
  exact (readCell (pack w (first w i)) j.unpair.2 j.unpair.1).trans
    (by unfold first;rw [packId (IHMS2.History.bound w i)];rfl)

theorem firstSingle (w i) :
    ∀ x, 0 < x → x < width w i → 0 < rows (first w i) 0 x := by
  obtain ⟨_,e⟩ := (certified w i).2
  intro x h l
  unfold first
  rw [e.base _ l]
  exact h

theorem atField (w i j x) :
    field w i (nativeTables.join j x) = rows (first w i) j x := by
  simp [field,nativeTables]

theorem finite (w i) : Tables.FiniteSheet (Marked.encode (rows (first w i))) := by
  refine ⟨(first w i).length + w,fun j x l => ?_⟩
  rcases l with a|a
  · exact basePad (IHMS2.History.bound w i) x j (by omega)
  simp [Marked.encode,rows,List.getElem?_eq_none (show (first w i).length ≤ x by omega),
    IHMS2.Columns.zero]

theorem valid (l : 0 < w) : ∀ p, nativeTables.ops.seeds (width w) (field w) p →
    nativeTables.Original w p := by
  rintro p ⟨i,t⟩
  obtain ⟨_,e⟩ := (certified w i).2
  exact nativeTables.seedOriginal (s:=width w) (atField w i) l e (basePad (IHMS2.History.bound w i)) t

theorem existsAt (d : Lead w j i) : ∃ p, nativeTables.ops.startSheet (width w) (field w) i p := by
  have pos {A B : IHMS2.Columns.Matrix} (h : MatLT A B) : 0 < B.length := by
    cases h <;> simp
  have a : 0 < width w i := pos d
  obtain ⟨_,e⟩ := (certified w i).2
  exact nativeTables.seedExists (atField w i) a e (finite w i)

theorem exactRoot (t : nativeTables.ops.startSheet (width w) (field w) i p)
    (l : nativeTables.ops.lift 0 p q) :
    nativeTables.ops.root q = 0 ∧ nativeTables.ops.span q 0 = width w i ∧
      ∀ j x, x < width w i → nativeTables.T q j x = num (rows (first w i) j x) := by
  obtain ⟨_,e⟩ := (certified w i).2
  exact nativeTables.matchRoot (atField w i) e (firstSingle w i) t l

end Input

end Arithmetic
#print axioms Arithmetic.Input.fieldPR
#print axioms Arithmetic.Input.valid
#print axioms Arithmetic.Input.existsAt
#print axioms Arithmetic.Input.exactRoot

end IHMS2.Internal.Chart
