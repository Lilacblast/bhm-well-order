import BHM.InnerTable

namespace IHMS2.Copies
open Columns Spine Field Letter
variable {M N Y : Rows} {a b c d h i j k m n p q r s t u v w x y z : Nat} {A B C D : Codes}

theorem gateWidth (l : Loses (trace M h s) (gate A n h))
    (t : Loses (gate A n h) (gate (trace M h s) m h)) : m < n := by
  have e := (gateInside (fun b => l.asym b) t).1
  rcases Nat.lt_trichotomy m n with b|b|b
  · exact b
  · subst m
    rw [gateSame (e.join (gateBefore A n h).rev)] at t
    exact False.elim ((Loses.irrefl _) t)
  obtain ⟨i,j,f,z⟩ := l
  by_cases a : BeforeCell n h i j
  · rw [gateLater a] at z;exact False.elim (traceMin _ _ _ _ z)
  exact False.elim (apart _ _ z (e.cell (by unfold BeforeCell at *;omega)))

namespace Repeat
variable (rep : Repeat M h r d s)
include rep

theorem noReturn (fit : r+d < s+n) (v : Site M h s (s+n)) : False := by
  have l := rep.site.near.2.1
  obtain ⟨u,t⟩ := Nat.exists_eq_add_of_le (by omega : d ≤ s+n)
  rw [Nat.add_comm d u] at t
  have route : s ∈ path M h (u+d) := t ▸ v.near.1.chain.1
  have prior := (rep.ins.middle (by omega : r ≤ u) rep.main.mem.le l _).mp route
  have pathP : r+d ∈ path M h (s+n) := by
    rw [t];exact (rep.ins.inner (Nat.le_refl _) _).mpr prior.2.2
  have m := Mate.between (rep.valid _) v.near.1 pathP (Nat.le_of_lt l)
    ((rep.site.near.1.chain.rank ((rep.valid _).canon _)).symm.trans
     (v.near.1.chain.rank ((rep.valid _).canon _)))
  exact Nat.not_le_of_gt l (v.near.2.2 _ m fit)

theorem zone (rx : r < x) (old : Site M h q x) (rq : Mate M h r q)
    (hit : Loses (trace M h s) (liftCode r d (bar M h q x)))
    (bound : Loses (liftCode r d (bar M h q x)) (bar M h s (r+d))) :
    r+d-s < x-q ∧ Loses (trace M h s) (trace M h (q+d)) ∧
      Loses (trace M h (q+d)) (bar M h s (r+d)) := by
  have a := rep.sendSite rx old
  have b := rep.seamTable rx old rq
  rw [IsSent.root rq.le] at a b
  rw [← rep.ins.shiftBar (show Moves h h r q from by have := rq.le; unfold Moves; omega)] at hit bound
  have width := gateWidth hit bound
  rw [Nat.add_sub_add_right] at width
  refine ⟨width,?_,a.below.trans bound⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨n,f⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt a.near.2.1)
  rw [f] at a hit
  have base := (replicaSite a b.peer.flip no hit).1
  exact rep.noReturn (by omega) base

theorem returned (rx : r < u) (v : Site M h (u+d) (u+d+n)) : Site M h u (u+n) := by
  rw [show u+d+n = u+n+d by omega] at v
  obtain ⟨z,b,t⟩ := rep.pullSite (by omega : r < u+n) v
  have t' : sent h h r d u ≤ sent h h r d z := by rw [IsSent.root (Nat.le_of_lt rx),t];omega
  have w := sentLe.mp t'
  rw [IsSent.root (by omega : r ≤ z)] at t
  rwa [show z = u by omega] at b

#print axioms gateWidth
#print axioms noReturn
#print axioms zone
#print axioms returned
end Repeat
end IHMS2.Copies
