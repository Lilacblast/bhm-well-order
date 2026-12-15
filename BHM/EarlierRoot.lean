import BHM.ReplicaEnd

namespace IHMS2.Copies
open Columns Spine Field Letter
variable {M N Y : Rows} {a b c d h i j k m n p q r s t u v w x y z : Nat} {A B C D : Codes}

theorem Choice.restrictTo (e : Choice M h q A b) (pos : 0 < h)
    (m : Mate M h u q) (l : b ≤ u) (low : ¬Loses B A)
    (pass : ∀ z, Mate M h z q → b ≤ z → z < u → ¬Loses (trace M h z) B) :
    Choice M h u B b := by
  refine ⟨e.mem.narrow m l,by omega,fun _ z t => pass z (t.join m),?_⟩
  intro k z t zb
  obtain ⟨v,r,w,p,q⟩ := e.cut k z (t.join m) zb
  exact ⟨v,r.narrow m (by omega),w,p,q.right low⟩

theorem weakerBar (a : Site M h q (q+n))
    (low : ¬Loses B (trace M h q)) (le : ¬Loses (bar M h q (q+n)) B)
    (e : Choice M h q B b) (ih : ∀ i, i ≤ q+n → GoodAt M i) :
    ¬Loses (trace M h b) (trace M h (q+n)) := by
  by_cases passed : ∀ z, Mate M h z q → b ≤ z → z < q →
      ¬Loses (trace M h z) (bar M h q (q+n))
  · have c : Choice M h q (bar M h q (q+n)) b := by
      by_cases z : h = 0
      · exact ⟨e.mem,e.base,by omega,by omega⟩
      exact e.restrictTo (by omega) (Mate.self _ _ _) e.mem.le le passed
    exact ih _ (Nat.le_refl _) h q a b c
  have ex : ∃ z, Mate M h z q ∧ b ≤ z ∧ z < q ∧ Loses (trace M h z) (bar M h q (q+n)) := by
    apply Classical.byContradiction; intro no
    exact passed fun z t l u bad => no ⟨z,t,l,u,bad⟩
  obtain ⟨u,⟨m,p,t,y⟩,least⟩ := leastWitness ex
  have pos : 0 < h := Nat.pos_of_ne_zero fun z => by have := e.base z;omega
  have lb := noChain (e.pass pos u m p t) low
  obtain ⟨site,same,twin⟩ := replicaSite a m.peer.flip lb y
  have ch := e.restrictTo pos m p le
    (fun z v l f bad => Nat.not_le_of_gt f (least z ⟨v,l,by omega,bad⟩))
  rw [same] at ch
  exact earlierCover p e.mem.le twin lb (ih _ (by omega) h u site b ch)

theorem Repeat.outer (a : Repeat M h r d s) (l : r < x) (b : q ≤ r)
    (old : Site M j q x) (new : Site M j q (x+d))
    (ch : Choice M j q (bar M j q (x+d)) u)
    (ih : ∀ i, i < x+d → GoodAt M i) :
    ¬Loses (trace M j u) (trace M j (x+d)) := by
  have pos := a.ins.pos
  have qx := old.near.2.1
  rw [a.ins.leftSign (Nat.le_trans ch.mem.le b) l]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt qx)
  refine weakerBar old (fun t => new.below.asym t) ?_ ch (fun _ t => ih _ (by omega))
  rw [barAdd, Nat.add_assoc q n d,barAdd]
  exact fun y => (gateShort (ptrOfPair old.near.1.chain (Nat.le_refl _))
    (by omega) (by omega : n < n+d)).asym y

#print axioms weakerBar
#print axioms Repeat.outer
end IHMS2.Copies
