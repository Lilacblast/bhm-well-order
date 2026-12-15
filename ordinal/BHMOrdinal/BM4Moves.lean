import BHMOrdinal.BM4Blocks

namespace IHMS2.BM4Bridge
open Columns Copies Spine Field Letter BHM.Ordinary BHM.Engine YesMetaZFC.BMS
variable {a b : BMSArray} {n x y z h j p s k i : Nat} {M : Rows}

variable {A B : ValidArray}

theorem heightOf (A : ValidArray) : UniformHeight (trimHeight A.raw) A.raw := by
  obtain ⟨n,u⟩ := rectangular_iff_exists_uniformHeight.mp A.rectangular_eq
  have t := uniformHeight_trimZeroRows u
  rwa [A.trimmed_eq] at t

theorem lastHeight (u : UniformHeight n a) (len : a.length = p+1) :
    maximalParentRow a =
      greatestBelow? n (fun j => (dad (fields a) j p).isSome) := by
  have pl : p < a.length := by omega
  have e : (a[p]?.map List.length).getD 0 = n := by
    rw [List.getElem?_eq_getElem pl]
    exact u _ (List.getElem_mem pl)
  rw [maximalParentRow,len]
  change greatestBelow? ((a[p]?.map List.length).getD 0) _ = _
  rw [e]
  apply Option.ext
  intro j
  rw [greatestBelow?_eq_some_iff,greatestBelow?_eq_some_iff]
  by_cases t : j < n
  · simp only [t,refParent u t pl]
    have w (i : Nat) (b : i < n) := refParent u b pl
    constructor
    · rintro ⟨l,v,m⟩
      exact ⟨l,v,fun i b d => m i b (by rw [w i b];exact d)⟩
    · rintro ⟨l,v,m⟩
      exact ⟨l,v,fun i b d => m i b (by rwa [w i b] at d)⟩
  · simp [t]

theorem peakOf (u : UniformHeight n a) (len : a.length = p+1)
    (act : Active h (fun j => fields a j p)) (par : dad (fields a) h p = some s) :
    maximalParentRow a = some h ∧ h < n := by
  have hn : h < n := Nat.lt_of_not_ge fun high =>
    (Nat.ne_of_gt act.1) (belowRows u high p)
  rw [lastHeight u len,greatestBelow?_eq_some_iff]
  refine ⟨⟨hn,by rw [par]; rfl,?_⟩,hn⟩
  intro i _ e
  apply Nat.le_of_not_gt
  intro hi
  rw [dadWhenZero (act.2 i hi)] at e
  contradiction

theorem popEq (u : UniformHeight n a) (len : a.length = p+1)
    (z : ∀ j, fields a j p = 0) (k) :
    decodeBM (YesMetaZFC.BMS.expand a k) = cols (fields a) 0 p := by
  have peak : maximalParentRow a = none := by
    rw [lastHeight u len,greatestBelow?_eq_none_iff]
    intro i _
    rw [dadWhenZero (z i)];rfl
  rw [YesMetaZFC.BMS.expand,trimDecode,expandRaw,len]
  simp only [peak]
  exact decodeTake (by omega)

theorem seedEq (n : Nat) : decodeBM (seed n) = [zero,ones n] := by
  have z : unpad (List.replicate n 0) = zero := by
    funext j; simp [unpad,List.getElem?_replicate,zero];split <;> rfl
  have o : unpad (List.replicate n 1) = ones n := by
    funext j; simp [unpad,List.getElem?_replicate,ones];split <;> rfl
  simp [decodeBM,BHM.Engine.read,seed,z,o]

theorem seedTerm (n : Nat) : Term short (decodeBM (seed n)) := by
  rw [seedEq]
  cases n with
  | succ j => exact .top j
  | zero =>
    have top : Term short [zero,ones 1] := .top 0
    have act : Active 0 (fun j => rows [zero,ones 1] j 1) := by
      refine ⟨by decide,fun j l => ?_⟩
      change ones 1 j = 0
      simp [ones,show ¬j < 1 by omega]
    have e : dad (rows [zero,ones 1]) 0 1 = some 0 := by decide
    have t := Term.next top (p:=1) rfl act e 1
    have v : Solid (rows [zero,ones 1]) 1 := by
      obtain ⟨M,g,_,o⟩ := backedIndex top.backed (p:=1) rfl
      exact o.flip.solid (by omega) (g.valid _)
    have w : blockStream (rows [zero,ones 1]) 0 1 0 0 = fun _ _ => 0 := by
      funext j i
      rw [blockStream,actualColumn (v.canon _) e (ordinaryRoot e).1]
      simp [drop,Nat.mod_one]
      rfl
    change Term short (BHM.Ordinary.cut (rows [zero,ones 1]) 0 1 0 1) at t
    rw [BHM.Ordinary.cut,w] at t
    exact t

theorem colsOfLength {L : Matrix} (l : L.length = n) : cols (rows L) 0 n = L := by
  rw [← l,rowsCols]

theorem cutLess (g : Solid M p) (par : dad M h p = some s) (t : Nat) :
    MatLT (cut M h p s t) (cols M 0 (p+1)) := by
  rw [cut,colsEnd,samePre]
  cases t with
  | zero => exact .shorter
  | succ t =>
    rw [stepCols,blockFirst g par (ordinaryRoot par).1]
    apply MatLT.first
    refine ⟨h,fun j l => if_pos l,?_⟩
    change rootCopy h _ _ h < M h p
    rw [rootCopy,if_neg (Nat.lt_irrefl _),zeroDelta (g.canon h) par (ordinaryRoot par).1]
    exact Nat.lt_succ_self _

theorem posDad (g : Solid M p) (v : 0 < M h p) : ∃ s, dad M h p = some s := by
  cases e : dad M h p with
  | some s => exact ⟨s,rfl⟩
  | none =>
    have q := g.canon h p (Nat.le_refl _)
    rw [e] at q
    exact False.elim (Nat.ne_of_gt v q)

theorem expansion (t : Term short (decodeBM A.raw)) (k : Nat) :
    Term short (decodeBM (A.expand k).raw) ∧
      ((A.expand k) = A ∨ MatLT (decodeBM (A.expand k).raw) (decodeBM A.raw)) := by
  have u := heightOf A
  by_cases en : A.raw.length = 0
  · have e : A.expand k = A := by
      apply ValidArray.ext
      rw [ValidArray.raw_expand,List.length_eq_zero_iff.mp en];rfl
    rw [e]
    exact ⟨t,.inl rfl⟩
  obtain ⟨p,len⟩ := Nat.exists_eq_succ_of_ne_zero en
  have l : (decodeBM A.raw).length = p+1 := by simpa [decodeBM]
  obtain ⟨M,uM,_,same⟩ := backedIndex t.backed l
  have g : Solid (fields A.raw) p := same.flip.solid (by omega) (uM.valid _)
  have a : Fits (fields A.raw) (p+1) (trimHeight A.raw) :=
    fun _ _ _ h => belowRows u h _
  rw [ValidArray.raw_expand]
  cases peak : pivot (fields A.raw) (trimHeight A.raw) p with
  | none =>
    have z : ∀ j, fields A.raw j p = 0 := fun j => congrFun ((pivotNone a).mp peak) j
    rw [popEq u len z]
    have less := prefixLen (M:=fields A.raw) (N:=fields A.raw) (Nat.lt_succ_self p) (fun _ _ _ => rfl)
    unfold fields at less
    rw [colsOfLength l] at less
    exact ⟨.pop t l z,.inr less⟩
  | some h =>
    obtain ⟨hn,act⟩ := pivotSome a peak
    obtain ⟨s,par⟩ := posDad g act.1
    rw [copyEq u len g par (peakOf u len act par).1 hn]
    have less := cutLess g par (short k (p-s))
    unfold fields at less
    rw [colsOfLength l] at less
    exact ⟨.next t l act par k,.inr less⟩

theorem fromBM4 (g : YesMetaZFC.BMS.Generated A) : Term short (decodeBM A.raw) := by
  induction g with
  | seed n => exact seedTerm n
  | expand _ k ih => exact (expansion ih k).1

/- These three abbreviations unfold to the declarations at lines 25–33 of
   Z2BM4/Source/Foundation/BMS/WellFoundedness.lean, without importing the
   proof of well-foundedness there. -/
abbrev Item := {a : ValidArray // YesMetaZFC.BMS.Generated a}
abbrev Move (a b : Item) := YesMetaZFC.BMS.Step a.val b.val
abbrev Earlier := Relation.TransGen Move
abbrev code (a : Item) := decodeBM a.val.raw

theorem std (a : Item) : BHM.Standard (some (code a)) := BHM.Ordinary.standard (fromBM4 a.property)

theorem ltOfMove {a b : Item} (e : Move a b) : MatLT (code a) (code b) := by
  obtain ⟨⟨k,eq⟩,ne⟩ := e
  unfold code
  rw [eq]
  exact (expansion (fromBM4 b.property) k).2.resolve_left (fun z => ne (eq.trans z))

theorem ltOfEarlier {a b : Item} (e : Earlier a b) : MatLT (code a) (code b) := by
  induction e with
  | single h => exact ltOfMove h
  | tail _ h ih => exact matTrans ih (ltOfMove h)

#print axioms std
#print axioms ltOfEarlier
end IHMS2.BM4Bridge
