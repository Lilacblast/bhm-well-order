import BHM.SentMatches

namespace IHMS2.Copies
open Columns Spine Field Letter
variable {M N Y : Rows} {a b c d h i j k m n p q r s t u v w x y z : Nat} {A B C D : Codes}

structure Layout (M : Rows) (h r d s : Nat) : Prop where
  valid : ∀ x, Solid M x
  ins : Insert M M r d h
  site : Site M h s (r+d)
  seam : Mate M h r (r+d)

namespace Layout
variable (rep : Layout M h r d s)
include rep

theorem extraRow (rx : r < x) (ru : r ≤ u) (up : u < r+d)
    (mv : Moves h j r u) (pair : ChainPair M j u (x+d)) :
    j = h ∧ u ∈ path M j (r+d) ∧ r ∈ path M j x := by
  obtain ⟨le,mid,old⟩ := (rep.ins.middle (Nat.le_of_lt rx) ru up _).mp pair.1
  refine ⟨Nat.le_antisymm le (Nat.le_of_not_gt fun l => ?_),mid,old⟩
  have lt : r < u := by unfold Moves at mv;omega
  have t := retainedAlong (priorRows rep.ins.link l) mid ru
  have low := ptrInPast (pastMem.mpr ⟨t,lt⟩)
  have high := ptrBound M j u
  have eq : ptr M j u = ptr M j (x+d) := congrArg indexOf pair.2
  rw [rep.ins.ptrShift rx] at eq
  split at eq <;> omega

theorem extra (rx : r < x) (ru : r ≤ u) (up : u < r+d)
    (mv : Moves h j r u) (m : Mate M j u (x+d)) :
    j = h ∧ Mate M h u s ∧ Mate M h r x := by
  obtain ⟨rfl,_,old⟩ := rep.extraRow rx ru up mv m.chain
  have loc := (rep.ins.inner (Nat.le_refl _) _).mpr old
  have g := rep.valid (x+d)
  have hi := (noDip (g.canon j) loc (Nat.le_of_lt up) m.chain.2).1
  have eq : M j (r+d) = M j (x+d) := by
    apply Nat.le_antisymm _ hi
    rw [← rep.seam.chain.rank ((rep.valid _).canon j),← m.chain.rank (g.canon j)]
    exact rep.ins.center (Nat.le_refl _) ((rep.ins.middle (Nat.le_of_lt rx) ru up _).mp m.chain.1).2.1 ru
  have seamM := Mate.between g m loc (Nat.le_of_lt up) eq
  have toP := m.narrow seamM (Nat.le_of_lt up)
  have us := rep.site.near.2.2 u toP up
  exact ⟨rfl,toP.narrow rep.site.near.1 us,
    (rep.ins.movesMatch rx (.inr ⟨rfl,Nat.le_refl _⟩)).mp seamM⟩

theorem classifyPosition (rx : r < x) (m : Mate M j u (x+d)) :
    (∃ z, Mate M j z x ∧ u = sent h j r d z) ∨
    (j = h ∧ r ≤ u ∧ Mate M h u s ∧ Mate M h r x) := by
  by_cases mv : Moves h j r u
  · rcases Nat.lt_or_ge u (r+d) with l|l
    · obtain ⟨t,z,b⟩ := rep.extra rx mv.ge l mv m
      exact .inr ⟨t,mv.ge,z,b⟩
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (by omega : d ≤ u)
    rw [Nat.add_comm d z] at m ⊢
    obtain ⟨hi,_⟩ := rep.ins.projected rx (by omega : r ≤ z) m.chain
    have b : Moves h j r z := by unfold Moves;omega
    exact .inl ⟨z,(rep.ins.movesMatch rx b).mp m,(b.sentEq d).symm⟩
  exact .inl ⟨u,(rep.ins.staysMatch rx mv).mp m,(stays mv d).symm⟩

theorem pullEarlier (rx : r < x) (m : Mate M j u (x+d)) (l : u < x+d) :
    ∃ z, Mate M j z x ∧ z < x ∧ u ≤ sent h j r d z := by
  rcases rep.classifyPosition rx m with ⟨z,f,e⟩|⟨rfl,_,t,_⟩
  · have lt : sent h j r d z < sent h j r d x := by
      rw [← e,(movesOf rx).sentEq];exact l
    exact ⟨z,f,sentLt.mp lt,Nat.le_of_eq e⟩
  refine ⟨r,by assumption,rx,?_⟩
  have ps := rep.site.near.2.1
  have us := t.le
  rw [(show Moves j j r r from .inr ⟨rfl,Nat.le_refl _⟩).sentEq]
  omega

theorem sendSite (rx : r < x) (t : Site M j q x) :
    Site M j (sent h j r d q) (x+d) := by
  have l := t.near.2.1
  have b := (sentBound h j r d q).2
  refine ⟨⟨(rep.ins.sentMatch rx).mpr t.near.1,by omega,?_⟩⟩
  · intro u m a
    obtain ⟨z,f,v,w⟩ := rep.pullEarlier rx m a
    exact Nat.le_trans w (sentLe.mpr (t.near.2.2 z f v))

theorem pullSite (rx : r < x) (t : Site M j q (x+d)) :
    ∃ z, Site M j z x ∧ q = sent h j r d z := by
  obtain ⟨u,m,lt,_⟩ := rep.pullEarlier rx t.near.1 t.near.2.1
  obtain ⟨z,near⟩ := lastMate m lt
  have base : Site M j z x := ⟨near⟩
  exact ⟨z,base,t.unique (rep.sendSite rx base)⟩

#print axioms pullSite
end Layout

namespace Repeat
variable (rep : Repeat M h r d s)
include rep

theorem seam : Mate M h r (r+d) := rep.main.mem.join rep.site.near.1

theorem layout : Layout M h r d s := ⟨rep.valid,rep.ins,rep.site,rep.seam⟩

theorem extraRow (rx : r < x) (ru : r ≤ u) (up : u < r+d)
    (mv : Moves h j r u) (pair : ChainPair M j u (x+d)) :
    j = h ∧ u ∈ path M j (r+d) ∧ r ∈ path M j x :=
  rep.layout.extraRow rx ru up mv pair

theorem extra (rx : r < x) (ru : r ≤ u) (up : u < r+d)
    (mv : Moves h j r u) (m : Mate M j u (x+d)) :
    j = h ∧ Mate M h u s ∧ Mate M h r x :=
  rep.layout.extra rx ru up mv m

theorem classifyPosition (rx : r < x) (m : Mate M j u (x+d)) :
    (∃ z, Mate M j z x ∧ u = sent h j r d z) ∨
    (j = h ∧ r ≤ u ∧ Mate M h u s ∧ Mate M h r x) :=
  rep.layout.classifyPosition rx m

theorem pullEarlier (rx : r < x) (m : Mate M j u (x+d)) (l : u < x+d) :
    ∃ z, Mate M j z x ∧ z < x ∧ u ≤ sent h j r d z :=
  rep.layout.pullEarlier rx m l

theorem sendSite (rx : r < x) (t : Site M j q x) :
    Site M j (sent h j r d q) (x+d) :=
  rep.layout.sendSite rx t

theorem pullSite (rx : r < x) (t : Site M j q (x+d)) :
    ∃ z, Site M j z x ∧ q = sent h j r d z :=
  rep.layout.pullSite rx t

#print axioms extra
#print axioms classifyPosition
#print axioms sendSite
#print axioms pullSite
end Repeat
end IHMS2.Copies
