import BHM.SeamBarrier

namespace IHMS2.Copies
open Columns Spine Field Letter
variable {M N Y : Rows} {a b c d h i j k m n p q r s t u v w x y z : Nat} {A B C D : Codes}

namespace Repeat
variable (rep : Repeat M h r d s)
include rep

theorem firstBelow (rx : r < x) (old : Site M h q x) (pos : 0 < h)
    (e : Choice M h q (bar M h q x) a) (ar : a < r) (rq : Mate M h r q)
    (hit : Loses (trace M h s) (liftCode r d (bar M h q x))) :
    ∃ u, Mate M h u q ∧ Mate M h r u ∧ r < u ∧ r+d-s < x-q ∧
      Loses (trace M h s) (trace M h (u+d)) ∧ Loses (trace M h (u+d)) (bar M h s (r+d)) ∧
      ∀ v, Mate M h v u → r ≤ v → v < u → ¬Loses (trace M h (v+d)) (bar M h s (r+d)) := by
  have bound := rep.sandwich pos e ar rq
  obtain ⟨width,lower,upper⟩ := rep.zone rx old rq hit bound
  have ex : ∃ u, Mate M h u q ∧ r ≤ u ∧ Loses (trace M h (u+d)) (bar M h s (r+d)) :=
    ⟨q,Mate.self _ _ _,rq.le,upper⟩
  obtain ⟨u,⟨m,l,v⟩,least⟩ := leastWitness ex
  have ru := rq.narrow m l
  have above : Loses (trace M h s) (trace M h (u+d)) := by
    rcases Nat.lt_or_eq_of_le m.le with k|k
    · apply hit.right
      rw [rep.ins.shiftTrace (show Moves h h r u from by unfold Moves;omega),liftSign]
      exact e.pass pos u m (by omega) k
    rwa [k]
  have strict : r < u := by
    rcases Nat.lt_or_eq_of_le l with t|t
    · exact t
    subst u
    rw [rep.ins.traceBase (Nat.le_refl _)] at above v
    rcases Nat.lt_or_eq_of_le rep.main.mem.le with l|l
    · exact False.elim (rep.main.pass pos r rep.main.mem (Nat.le_refl _) l v)
    rw [l] at above
    exact False.elim (above.asym above)
  exact ⟨u,m,ru,strict,width,above,v,fun v t l w b =>
    Nat.not_le_of_gt w (least v ⟨t.join m,l,b⟩)⟩

theorem rewindChoice (pos : 0 < h) (ru : Mate M h r u)
    (equal : liftCode r d A = bar M h s (r+d))
    (passed : ∀ v, Mate M h v u → r ≤ v → v < u → ¬Loses (trace M h (v+d)) (bar M h s (r+d))) :
    Choice M h u A r := by
  refine ⟨ru,by omega,?_,?_⟩
  · intro _ v m l t
    have z := passed v m l t
    rwa [rep.ins.shiftTrace (show Moves h h r v from by unfold Moves;omega),← equal,liftSign] at z
  intro _ v m vr
  obtain ⟨w,z,b,l,small⟩ := rep.main.cut pos v ((m.narrow ru (Nat.le_of_lt vr)).join rep.main.mem) vr
  refine ⟨w,(z.narrow rep.main.mem (Nat.le_of_lt l)).join ru,b,l,?_⟩
  rw [← liftSign (r:=r) (d:=d),equal,fixedTrace _ _ (Nat.le_of_lt l)]
  exact small

theorem collision (rx : r < x) (old : Site M h q x) (pos : 0 < h)
    (e : Choice M h q (bar M h q x) a) (ar : a < r) (rq : Mate M h r q)
    (ih : ∀ i, i < x+d → GoodAt M i)
    (hit : Loses (trace M h s) (liftCode r d (bar M h q x))) : False := by
  obtain ⟨u,m,ru,l,width,above,v,passed⟩ := rep.firstBelow rx old pos e ar rq hit
  have oldS := rep.site
  have fit := oldS.near.2.1
  let n := r+d-s
  have eq : r+d = s+n := (Nat.add_sub_of_le (Nat.le_of_lt fit)).symm
  have matchU := (rep.ins.movesMatch rx (movesOf l)).mpr (m.join old.near.1)
  have same := rep.seamTable rx old rq
  rw [IsSent.root rq.le] at same
  have link := same.join ((rep.ins.movesMatch rx (show Moves h h r q from by have := rq.le;unfold Moves;omega)).mpr old.near.1)
  have peer := link.peer.join matchU.peer.flip
  rw [eq] at oldS v
  obtain ⟨site,barEq,twin⟩ := replicaSite oldS peer (fun z => above.asym z) v
  have earlier := rep.returned l site
  have cap : liftCode r d (bar M h u (u+n)) = bar M h s (r+d) := by
    rw [← rep.ins.shiftBar (movesOf l),show u+n+d = u+d+n by omega,← barEq,← eq]
  have chosen := rep.rewindChoice pos ru cap passed
  have uBound := m.le
  have lt : u+n < x+d := by unfold n;omega
  have ok := ih _ lt h u earlier r chosen
  rw [← rep.ins.leftSign (Nat.le_refl r) (by omega : r < u+n),
    show u+n+d = u+d+n by omega,(delayExact M (by omega : r ≤ u+d) n).order] at ok
  have after := (resumeSign twin).mp above
  rw [show resumeAt h n (trace M h s) = delayCode n (trace M h r) from rep.seamResume] at after
  exact ok after

#print axioms firstBelow
#print axioms rewindChoice
#print axioms collision
end Repeat
end IHMS2.Copies
