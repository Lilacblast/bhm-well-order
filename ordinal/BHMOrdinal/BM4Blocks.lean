import BHMOrdinal.BM4Parents

namespace IHMS2.BM4Bridge
open Columns Copies Spine Field Letter BHM.Ordinary BHM.Engine YesMetaZFC.BMS
variable {a b : BMSArray} {n x y z h j p s k i : Nat} {M : Rows}

theorem trimDecode (a : BMSArray) : decodeBM (trimZeroRows a) = decodeBM a := by
  unfold decodeBM BHM.Engine.read trimZeroRows
  rw [List.map_map]
  apply List.map_congr_left
  intro v m
  funext r
  simp only [Function.comp_apply,unpad,List.getElem?_take]
  split
  · rfl
  next e =>
    cases k : v[r]? with
    | none => rfl
    | some w =>
      have zeroV : w = 0 := by
        apply Classical.byContradiction
        intro nz
        exact e (Nat.lt_of_lt_of_le (row_lt_supportHeight_of_getElem?_eq_some v r w k nz)
          (supportHeight_le_trimHeight_of_mem m))
      subst w; rfl

theorem decodeTake (l : p ≤ a.length) :
    decodeBM (a.take p) = cols (fields a) 0 p := by
  apply List.ext_getElem?; intro x
  rcases Nat.lt_or_ge x p with hx|hx
  · have xa := Nat.lt_of_lt_of_le hx l
    simp [decodeBM,BHM.Engine.read,List.getElem?_take_of_lt hx,cols,List.getElem?_range hx,
      fields,rows,List.getElem?_eq_getElem xa]
  · rw [List.getElem?_eq_none (by simp [decodeBM]; omega),
        List.getElem?_eq_none (by simp [hx])]

theorem asc (u : UniformHeight n a) (t : s+i < a.length) (r : j < n) :
    ascending a h s i j = true ↔ j < h ∧ Live (drop (fields a) s) j i := by
  have chain := chainEq (a:=a) (j:=j) (fun _ v => refParent u r v) t (Nat.le_refl _)
  have eq := inDrop (Y:=fields a) (j:=j) (Nat.le_add_right s i)
  rw [Nat.add_sub_cancel_left] at eq
  rw [← eq]
  simp only [ascending,isAncestor,chain,List.contains_iff_mem,List.mem_reverse,Bool.and_eq_true,
    Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq]
  by_cases v : i = 0
  · subst i; simp [memLast]
  · simp [v,pastMem,show s < s+i by omega]

noncomputable def getB (M : Rows) (h p s r k : Nat) := cols (getBx M h p s r k) 0 (p-r)

theorem getBZero (l : r ≤ p) (M : Rows) (h s) :
    cols M 0 r ++ getB M h p s r 0 = cols M 0 p := by
  have t := colsAdd M 0 r (p-r)
  rw [Nat.add_sub_of_le l,Nat.zero_add] at t
  rw [t]
  simp [getB,cols,getBx]

noncomputable def repeatBlocks (M : Rows) (h p s r k : Nat) :=
  (List.range k).flatMap fun i => getB M h p s r (i+1)

theorem blockAt (M : Rows) (h p s r k) :
    cols (blockStream M h p s r) (k*(p-r)) (p-r) = getB M h p s r (k+1) := by
  unfold getB cols
  apply List.map_congr_left
  intro i m
  have d : loc (p-r) (k*(p-r)+i) = (k,i) := locFlat (v:=(k,i)) (List.mem_range.mp m)
  have q : (k*(p-r)+i)/(p-r) = k := congrArg Prod.fst d
  have t : (k*(p-r)+i)%(p-r) = i := congrArg Prod.snd d
  funext j
  rw [blockStream,q,t,Nat.zero_add]

theorem repeatEq (M : Rows) (h p s r k) :
    repeatBlocks M h p s r k = cols (blockStream M h p s r) 0 (k*(p-r)) := by
  induction k with
  | zero => simp [repeatBlocks,cols]
  | succ k ih =>
    rw [Nat.succ_mul,colsAdd,Nat.zero_add,blockAt,← ih]
    simp only [repeatBlocks,List.range_succ,List.flatMap_append,List.flatMap_singleton]

theorem compBlock (u : UniformHeight n a) (len : a.length = p+1)
    (g : Solid (fields a) p) (par : dad (fields a) h p = some s) (k : Nat) :
    decodeBM (copyBlock a (YesMetaZFC.BMS.slice a s (p-s)) h s k (a[p]?.getD [])) =
    getB (fields a) h p s s k := by
  have sp := (dadPath par).2
  have sl : s < a.length := by omega
  have pl : p < a.length := by omega
  have size : (YesMetaZFC.BMS.slice a s (p-s)).length = p-s := by simp [YesMetaZFC.BMS.slice,len]; omega
  apply List.ext_getElem (by simp [decodeBM,copyBlock,size,getB])
  intro i li ri
  have ip : i < p-s := by simpa [getB] using ri
  have ia : s+i < a.length := by omega
  have nlt : i < (YesMetaZFC.BMS.slice a s (p-s)).length := size.symm ▸ ip
  have get : (YesMetaZFC.BMS.slice a s (p-s))[i] = a[s+i] := by
    simp [YesMetaZFC.BMS.slice]
  have head : (YesMetaZFC.BMS.slice a s (p-s)).head?.getD [] = a[s] := by
    simp [List.head?_eq_getElem?,YesMetaZFC.BMS.slice,List.getElem?_take_of_lt (Nat.sub_pos_of_lt sp),
      List.getElem?_eq_getElem sl]
  have el (x : Nat) (l : x < a.length) : a[x].length = n := u _ (List.getElem_mem l)
  have atE (x : Nat) (l : x < a.length) (j : Nat) (r : j < n) :
      a[x][j]? = some (fields a j x) := by
    have e := entrySpec u l r
    rw [entry?, List.getElem?_eq_getElem l] at e
    exact e
  simp only [decodeBM,BHM.Engine.read,copyBlock,getB,cols,List.getElem_map,List.getElem_mapIdx,
    List.getElem_range,Nat.zero_add]
  rw [get,head,List.getElem?_eq_getElem pl]
  funext j
  rw [actualColumn (g.canon _) par (ordinaryRoot par).1]
  simp only [unpad,List.getElem?_mapIdx,drop,delta,Nat.add_sub_of_le (Nat.le_of_lt sp),
    Nat.add_zero]
  rcases Nat.lt_or_ge j n with jl|jl
  · simp only [atE _ ia j jl,atE _ pl j jl,atE _ sl j jl,
      Option.getD_some,Option.map_some,asc u ia jl]
    split <;> rfl
  · rw [List.getElem?_eq_none (show a[s+i].length ≤ j by rw [el]; exact jl)]
    simp [belowRows u jl]

theorem copyEq (u : UniformHeight n a) (len : a.length = p+1)
    (g : Solid (fields a) p) (par : dad (fields a) h p = some s)
    (peak : maximalParentRow a = some h) (hn : h < n) (k : Nat) :
    decodeBM (YesMetaZFC.BMS.expand a k) = cut (fields a) h p s (short k (p-s)) := by
  have sp := (dadPath par).2
  rw [YesMetaZFC.BMS.expand,trimDecode,expandRaw,len]
  simp only [peak,refParent u hn (show p < a.length by omega),par]
  have pre := decodeTake (a:=a) (p:=s) (by omega)
  have eq := compBlock u len g par
  unfold decodeBM BHM.Engine.read at pre eq
  change (a.take s ++ _).map unpad = _
  rw [List.map_append,List.map_flatMap,pre,List.range_succ_eq_map,List.flatMap_cons,
    List.flatMap_map,eq 0,← List.append_assoc,getBZero (Nat.le_of_lt sp),BHM.Ordinary.cut,short,← repeatEq]
  have agree : (fun t : Nat => (copyBlock a (YesMetaZFC.BMS.slice a s (p-s)) h s t.succ (a[p]?.getD [])).map unpad) =
      (fun t => getB (fields a) h p s s (t+1)) := funext (fun t => eq (t+1))
  rw [agree]
  rfl

#print axioms trimDecode
#print axioms copyEq
end IHMS2.BM4Bridge
