import BHM.TraceSuffix

namespace IHMS2.Copies
open Columns Spine Field Letter Marked
variable {M N : Rows} {a b d h i j k m n p q r s t u v w x y z : Nat}

/-- The first return obstructs passing to its left throughout the interval. -/
theorem Kept.window (g : Kept M) (pos : 0 < k) (site : Site M k x v)
    (vy : v < y) (m : Mate M k v y)
    (high : ∀ z, v ≤ z → z < y → Mate M k z y → ¬Loses (trace M k z) (trace M k x)) :
    ¬Loses (trace M k v) (trace M k y) := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    obtain ⟨q,c⟩ := lastMate m vy
    have s : Site M k q y := ⟨c⟩
    obtain ⟨u,f⟩ := choiceExists M k q (bar M k q y)
    have vq := c.2.2 v m vy
    have xy := site.near.1.join m
    have xv := site.near.2.1
    have xq := xy.narrow c.1 (by omega)
    have xu : x < u := by
      apply Nat.lt_of_not_ge; intro b
      exact f.pass pos x xq b (by omega) (s.below.left (high q vq c.2.1 c.1))
    have uy := f.mem.join c.1
    have vu : v ≤ u := by
      apply Nat.le_of_not_gt; intro l
      exact Nat.not_le_of_gt xu (site.near.2.2 u (uy.narrow m (Nat.le_of_lt l)) l)
    have step := g.good y k q s u f
    rcases Nat.eq_or_lt_of_le vu with eq|l
    · rwa [← eq] at step
    have below := Nat.lt_of_le_of_lt f.mem.le c.2.1
    exact noChain (ih u below l (m.narrow uy vu) (fun z a b r =>
      high z a (Nat.lt_trans b below) (r.join uy))) step

theorem Kept.certificate (g : Kept M) (e : SameUntil M N w) :
    BSource N w (w - ·) := by
  have base (x) (l : x < w) : N 0 x = x := (e x l 0).symm.trans (g.address _)
  refine ⟨⟨fun x l => ⟨by omega,by omega⟩,?_,?_⟩,base,
    fun _ l => (e.solid l (g.valid _)).canon,?_⟩
  · intro x l y a b
    rw [base _ l,base _ (by omega)]
    exact a
  · intro x l t;omega
  intro k pos x v y xv vy yw a gap b high
  have vw := Nat.lt_trans vy yw
  have xvM := (e.level g.valid vw).mpr a
  have vyM := (e.level g.valid yw).mpr b
  have site : Site M k x v := by
    refine ⟨⟨xvM,xv,?_⟩⟩
    intro z m l
    apply Nat.le_of_not_gt; intro t
    exact gap z ⟨e.pathAt vw k ▸ m.chain.1,Nat.le_of_lt t⟩ t l
      ((e.level g.valid (Nat.lt_trans l vw)).mp (xvM.narrow m (Nat.le_of_lt t)))
  apply (e.sign g.valid vy yw vyM).mpr
  intro f
  refine g.window pos site vy vyM ?_ f.whole
  intro z vz zy m
  have xz := Nat.lt_of_lt_of_le xv vz
  have zw := Nat.lt_trans zy yw
  have t := (xvM.join vyM).narrow m (Nat.le_of_lt xz)
  have c := high z ⟨e.pathAt yw k ▸ m.chain.1,vz⟩ zy ((e.level g.valid zw).mp t)
  intro l
  exact c ((e.sign g.valid xz zw t).mpr (fun u => l.asym u.whole))

theorem Kept.certified (g : Kept M) (w : Nat) : Certified (cols M 0 w) := by
  unfold Certified
  rw [colsSize]
  exact ⟨_,g.certificate (fun i l j => (colsRead _ l j).symm)⟩

#print axioms Kept.certified
end IHMS2.Copies
