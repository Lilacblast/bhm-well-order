import BHM.LocalParents

namespace IHMS2.Copies
open Columns Spine Field Letter
variable {M N Y : Rows} {a b c d h i j k m n p q r s t u v w x y z : Nat} {A B C D : Codes}

structure Peer (M : Rows) (h q u : Nat) : Prop where
  dadEq : dad M h q = dad M h u

theorem Mate.peer (m : Mate M h q u) : Peer M h q u := ⟨m.chain.2⟩

theorem Peer.flip (m : Peer M h q u) : Peer M h u q :=
  ⟨m.dadEq.symm⟩

theorem Peer.join (a : Peer M h q u) (b : Peer M h u x) : Peer M h q x :=
  ⟨a.dadEq.trans b.dadEq⟩

theorem gateExternal (v : 0 < n) (high : Loses (trace M h u) (gate (trace M h u) n h)) :
    ptr M h (u+n) ≤ u := by
  obtain ⟨i,j,e,l⟩ := high
  by_cases b : BeforeCell i j n h
  · exact False.elim (apart _ _ l ((gateBefore _ _ _).cell b))
  by_cases a : BeforeCell n h i j
  · rw [gateLater a] at l;exact False.elim (traceMin _ _ _ _ l)
  unfold BeforeCell at a b
  obtain rfl : i = n := by omega
  obtain rfl : j = h := by omega
  rw [gateAt,trace,if_neg (by omega)] at l
  unfold edge at l
  split at l
  · assumption
  simp [lt] at l

theorem replicaPair (v : 0 < n) (m : Mate M h q (q+n)) (a : Peer M h q u)
    (low : ¬Loses (trace M h u) (trace M h q)) (high : Loses (trace M h u) (gate (trace M h q) n h)) :
    ChainPair M h u (u+n) := by
  obtain ⟨before,same,le⟩ := gateInside low high
  have path : u ∈ Copies.path M h (u+n) :=
    segmentPath (i:=0) before (Nat.le_refl _) m.chain.1
  rw [same] at high
  have l := gateExternal v high
  have k := ptrOfPair m.chain (Nat.le_refl _)
  rw [traceExternal v l,traceExternal v k,lt] at le
  have t : ptr M h (q+n) = ptr M h u := congrArg indexOf (m.chain.2.symm.trans a.dadEq)
  exact ⟨path,indexInj (Nat.le_antisymm (by omega : ptr M h u ≤ ptr M h (u+n))
    (ptrExternal path l))⟩

theorem barAdd (M : Rows) (h s n) : bar M h s (s+n) = gate (trace M h s) n h := by simp [bar]

/-- The endpoints need not agree above the active row. We transfer just
the segment path and any alleged intervening mate, stopping before (n,h). -/
theorem replicaSite (a : Site M h q (q+n)) (b : Peer M h q u)
    (low : ¬Loses (trace M h u) (trace M h q)) (high : Loses (trace M h u) (bar M h q (q+n))) :
    Site M h u (u+n) ∧ bar M h q (q+n) = bar M h u (u+n) ∧
      EarlierCode (trace M h q) (trace M h u) n h := by
  have l := a.near.2.1
  rw [barAdd] at high
  have m := replicaPair (by omega) a.near.1 b low high
  obtain ⟨t,k,_⟩ := gateInside low high
  refine ⟨⟨⟨⟨m⟩,by omega,?_⟩⟩,by rw [barAdd,barAdd,k],t⟩
  intro z pair zp
  apply Nat.le_of_not_gt; intro uz
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt uz)
  have au : dad M h (u+i) = dad M h u := pair.chain.2.trans m.2.symm
  have eq : ptr M h (u+i) = ptr M h (q+n) :=
    congrArg indexOf (au.trans (b.dadEq.symm.trans a.near.1.chain.2))
  have t1 := t.1 i (by omega) h
  have bound := ptrLe au
  rw [traceExternal (by omega) bound,eq] at t1
  have rev : ptr M h (q+n) ≤ q := ptrLe a.near.1.chain.2.symm
  have test : edge q (ptr M h (q+i)) = edge q (ptr M h (q+n)) := by
    simp only [trace,if_neg (by omega : ¬(i = 0 ∧ h < h))] at t1
    rw [t1,edge,if_pos rev]
  have p : Mate M h (q+i) (q+n) :=
    ⟨⟨segmentPath t.rev (Nat.le_refl _) pair.chain.1,indexInj ((edgeSign _ _ _).1.mp test)⟩⟩
  have v := a.near.2.2 _ p (by omega)
  omega

#print axioms replicaSite
end IHMS2.Copies
