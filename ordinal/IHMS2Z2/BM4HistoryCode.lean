import IHMS2Z2.BM4HistoryRun

/-! Enumerate expansion histories. Test the bound on the final matrix only.
    Row zero in the encoded matrix records the column address. -/
namespace IHMS2.History

open Columns Copies Spine BHM.Engine Primrec

variable {α : Type} [Primcodable α]

def tagged (a : Data) := BHM.number 0 (BHM.Engine.read a)
def address (a : Data) : Rows := fun j x =>
  if j = 0 then x else rows (BHM.Engine.read a) (j-1) x

theorem taggedEq (a : Data) : tagged a = cols (address a) 0 a.length := by
  have e := BHM.number_cols (address a) (rows (BHM.Engine.read a)) 0 0
    (BHM.Engine.read a).length (fun _ _ => rfl) (fun _ _ _ => rfl)
  rw [rowsCols,readLen] at e
  exact e

theorem taggedPR {a : α → Data} {n : α → Nat} (ha : Primrec a) (hn : Primrec n) :
    Primrec fun z => pack (n z) (tagged (a z)) := by
  have g : Grid (fun z => address (a z)) :=
    ⟨Primrec.ite (Primrec.eq.comp (fst.comp snd) (const 0)) (snd.comp snd)
      (((gridOfData ha).pre fst).cell (nat_sub.comp (fst.comp snd) (const 1)) (snd.comp snd))⟩
  exact (g.columns hn (const 0) (list_length.comp ha)).of_eq fun z => by rw [taggedEq]

theorem taggedBound (a : Data) : Below (width a + 1) (tagged a) := by
  rw [taggedEq]
  apply colsBelow (w := a.length) _ (by omega)
  intro x l j d
  simp only [address, if_neg (by omega : j ≠ 0)]
  exact stored a x l _ (by omega)

def fits (w : Nat) (a : Data) : Prop :=
  0 < w ∧ (pack w (tagged a)).map trim = (pack (width a+1) (tagged a)).map trim

instance (w a) : Decidable (fits w a) := by unfold fits; infer_instance

theorem fitsIff (w : Nat) (a : Data) : fits w a ↔ 0 < w ∧ Below w (tagged a) := by
  unfold fits
  apply and_congr_right
  intro d
  constructor
  · intro e
    have eq := congrArg (fun v => BHM.Engine.read v) e
    simp only [BHM.Engine.read,List.map_map,Function.comp_def,unpadTrim] at eq
    change BHM.Engine.read (pack w (tagged a)) =
      BHM.Engine.read (pack (width a+1) (tagged a)) at eq
    rw [packId (taggedBound a)] at eq
    intro x h
    rw [← eq] at h
    obtain ⟨_,u,rfl⟩ := List.mem_map.mp h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp u
    exact padEnds _ _
  intro t
  exact trimmedRead (properPack d _) (properPack (Nat.succ_pos _) _)
    ((packId t).trans (packId (taggedBound a)).symm)

def matrix (w i : Nat) : Matrix := if fits w (raw i) then tagged (raw i) else []
def data (w i : Nat) := pack w (matrix w i)

theorem dataPR : Primrec₂ data := by
  have narrow : Primrec (fun z : Nat × Nat => pack z.1 (tagged (raw z.2))) :=
    taggedPR (rawPR.comp snd) fst
  have full : Primrec (fun z : Nat × Nat => pack (width (raw z.2)+1) (tagged (raw z.2))) :=
    taggedPR (rawPR.comp snd) (Primrec.succ.comp (widthPR (rawPR.comp snd)))
  have pred : PrimrecPred (fun z : Nat × Nat => fits z.1 (raw z.2)) :=
    (nat_lt.comp (const 0) fst).and (Primrec.eq.comp
      (list_map (g := fun _ => trim) narrow (trimming snd))
      (list_map (g := fun _ => trim) full (trimming snd)))
  exact (Primrec.ite pred narrow (const [])).of_eq fun z => by
    simp only [data,matrix]; split <;> rfl

theorem rep (w i : Nat) : ∃ L, BHM.Standard (some L) ∧ matrix w i = BHM.number 0 L := by
  unfold matrix
  split
  · exact ⟨_,(rawReach i).domain.2,rfl⟩
  exact ⟨[],.zero,rfl⟩

theorem certified (w i : Nat) :
    Columns.Finite (matrix w i) ∧ Columns.Certified (matrix w i) := by
  obtain ⟨L,s,e⟩ := rep w i
  obtain ⟨M,v,t,f⟩ := (show BHM.Invariant _ from s.valid)
  rw [e]
  exact ⟨f,by rw [t]; exact v.certified _⟩

theorem bound (w i : Nat) : Below w (matrix w i) := by
  unfold matrix
  split
  · exact ((fitsIff ..).mp ‹_›).2
  exact fun _ m => by cases m

theorem onto {A : Matrix} {w : Nat} (s : BHM.Standard (some A)) (h : 0 < w)
    (b : Below w (BHM.number 0 A)) : ∃ i, matrix w i = BHM.number 0 A := by
  obtain ⟨i,e⟩ := rawOnto s
  have u : tagged (raw i) = BHM.number 0 A := congrArg _ e
  refine ⟨i,?_⟩
  rw [matrix,if_pos ((fitsIff ..).mpr ⟨h,by rw [u];exact b⟩),u]

def test (m u v : Nat) := matLT (data m u) (data m v)
def Lead (w i j : Nat) := MatLT (matrix w i) (matrix w j)

theorem testPR : Primrec (fun z : Nat × Nat × Nat => test z.1 z.2.1 z.2.2) :=
  compareData (dataPR.comp fst (fst.comp snd)) (dataPR.comp fst (snd.comp snd))

theorem testIff (m u v : Nat) : test m u v = true ↔ Lead m u v := by
  by_cases h : 0 < m
  · unfold test data Lead
    rw [matSign (properPack h _) (properPack h _),packId (bound m u),packId (bound m v)]
  simp only [test,data,Lead,matrix,fits,h,false_and,if_false]
  exact iff_of_false (by change ¬matLT [] [] = true; decide) matIrrefl

theorem topPack (w : Nat) : Primrec (fun i => pack w (matrix w i)) :=
  dataPR.comp (const w) Primrec.id

end IHMS2.History
