import BHM.FlatJoin

namespace IHMS2.Copies
open Columns Spine
variable {M N : Rows} {p s h x y j r d : Nat}

theorem colsAdd (M : Rows) (i u v : Nat) :
    cols M i (u+v) = cols M i u ++ cols M (i+u) v := by
  simp [cols,List.range_add,Function.comp_def,Nat.add_assoc]

def roll (M : Rows) (h p r : Nat) : Rows := fun j x =>
  if x < r then M j x else word (drop M r) (p-r) h j (x-r)

theorem rollDrop (M : Rows) (h p r) :
    drop (roll M h p r) r = word (drop M r) (p-r) h := by
  funext j i
  simp [roll,drop,Nat.not_lt_of_ge (Nat.le_add_right r i)]

theorem rollPre (M : Rows) (h p r) : SameUntil M (roll M h p r) p := by
  intro i l j
  rw [roll]
  split
  · rfl
  next a =>
    rw [wordStart (by omega)]
    simp [drop,Nat.add_sub_of_le (Nat.le_of_not_lt a)]

theorem rollAt (m : Candidate M h p r) (j : Nat) :
    roll M h p r j p = if j < h then M j p else M j r := by
  obtain ⟨rp,a⟩ := m
  have fit := Nat.le_of_lt rp
  have b := Nat.sub_pos_of_lt rp
  have t := wordStep (Nat.ne_of_gt b) a j 0
  rw [Nat.add_zero] at t
  rw [roll,if_neg (Nat.not_lt_of_ge fit),t]
  simp only [rebase,liveZero,and_true,wordStart b,delta,drop,Nat.add_zero,Nat.add_sub_of_le fit]
  split
  next l =>
    have q := insideRank ((inDrop fit).mpr (a j l)) (memLast M j p) rp
    omega
  omega


theorem rolled (g : Solid M p) (e : dad M h p = some s) (m : Tmp M h p s r) :
    Ahead M (roll M h p r) p h :=
  ⟨rollPre M h p r,fun j l => by rw [rollAt (m.candidate (g.canon h) e),if_pos l]⟩

theorem isOutput (g : Solid M p) (e : dad M h p = some s) (m : Tmp M h p s r)
    (k : Nat) :
    output M h p s r k = cols (roll M h p r) 0 (p+k*(p-r)) := by
  have fit := Nat.le_of_lt (m.candidate (g.canon h) e).1
  have eq : blockStream M h p s r = drop (roll M h p r) p := by
    rw [blockMatch (g.canon h) e m (M:=M) ⟨fun _ _ _ => rfl,fun _ _ => rfl⟩,
      ← rollDrop]
    funext j i
    simp [drop,← Nat.add_assoc,Nat.add_sub_of_le fit]
  rw [output,colsAdd,Nat.zero_add,eq,equalLen (rollPre M h p r)]
  simp [cols,drop]

theorem rolling (g : Solid M p) (e : dad M h p = some s) (m : Tmp M h p s r) :
    Insert (roll M h p r) (roll M h p r) r (p-r) h := by
  have a := m.candidate (g.canon h) e
  have pos := Nat.sub_pos_of_lt a.1
  have rp := Nat.le_of_lt a.1
  have seam := rolled g e m
  have b := (m.ready g e).move seam (by rw [rollAt a,if_neg (Nat.lt_irrefl _)])
  refine ⟨pos,fun _ _ _ => rfl,fun _ _ => rfl,?_,?_,?_⟩
  · rw [Nat.add_sub_of_le rp];exact b.link
  · rw [Nat.add_sub_of_le rp];exact b.floor
  intro j x rx
  rw [Nat.add_sub_of_le rp,← seam.1 _ a.1]
  have b : roll M h p r j (x+(p-r)) =
      word (drop M r) (p-r) h j (p-r+(x-r)) := by
    rw [roll,if_neg (by omega : ¬ x+(p-r) < r),show x+(p-r)-r=p-r+(x-r) by omega]
  rw [b,wordStep (Nat.ne_of_gt pos) a.2]
  have same : word (drop M r) (p-r) h j (x-r) = roll M h p r j x := by
    rw [← rollDrop];simp [drop,Nat.add_sub_of_le rx]
  have mem := inDrop (Y:=roll M h p r) (j:=j) rx
  rw [rollDrop] at mem
  by_cases low : j < h
  · simp [rebase,same,mem,low,← seam.2 _ low,delta,drop,Nat.add_sub_of_le rp]
  simp [rebase,same,low]

#print axioms isOutput
#print axioms rolling


theorem rollValid (g : Solid M p) (e : dad M h p = some s) (m : Tmp M h p s r)
    (x : Nat) : Solid (roll M h p r) x := by
  have a := rolling g e m
  have pd := a.pos
  have o := rolled g e m
  have rp := (m.candidate (g.canon h) e).1
  have b : Solid (roll M h p r) p := by
    constructor
    intro j v t
    rcases Nat.lt_or_eq_of_le t with l|l
    · exact (o.1.solid l (g.shorter t)).canon j v (Nat.le_refl _)
    subst v
    rcases Nat.lt_or_ge j h with u|u
    · rw [← o.2 j u,← o.dad u,g.canon j _ t]
      cases z : dad M j p with
      | none => rfl
      | some y => simp [o.1 _ (dadPath z).2]
    have y := a.upperCanon u ((o.1.solid rp (g.shorter (Nat.le_of_lt rp))).canon j)
    rwa [Nat.add_sub_of_le (Nat.le_of_lt rp)] at y
  have head : Solid (roll M h p r) (r+(p-r)) := by rwa [Nat.add_sub_of_le (Nat.le_of_lt rp)]
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rcases (Nat.lt_or_ge p x).symm with l|l
    · exact b.shorter l
    have eq : x = x-(p-r)+(p-r) := by omega
    have old := ih (x-(p-r)) (by omega)
    exact eq.symm ▸ a.extend head old


theorem rollSite (g : Solid M p) (e : dad M h p = some s) (m : Tmp M h p s r) :
    Site (roll M h p r) h s p := by
  have o := rolled g e m
  have sp := (dadPath e).2
  have rp := (m.candidate (g.canon h) e).1
  have f := (rolling g e m).highDad (Nat.le_refl _)
  rw [Nat.add_sub_of_le (Nat.le_of_lt rp),← o.1.dadEq rp,m.1,o.1.dadEq sp] at f
  refine ⟨⟨⟨⟨o.path ▸ (ordinaryRoot e).1.2,f.symm⟩⟩,sp,?_⟩⟩
  intro y d yp
  have t : Tmp M h p s y := by
    refine ⟨?_,o.path.symm ▸ d.chain.1⟩
    rw [o.1.dadEq yp,o.1.dadEq sp,d.chain.2,f]
  exact t.bound (g.canon _) e

#print axioms rollValid
#print axioms rollSite
end IHMS2.Copies
