import BHM.Address

namespace BHM
open IHMS2 IHMS2.Columns IHMS2.Copies IHMS2.Spine
variable {M Y : Rows} {a b h p n s x y r k j v w : Nat}

/-- The candidates from the decreasing lower-parent walk in BHM.
The special root, encoded by its successor, sets the strict lower cutoff. -/
def roots (Y : Rows) (h p s : Nat) :=
  (past Y h p).reverse.filter fun r =>
    decide (indexOf (dad Y h s) ≤ r ∧ dad Y h r = dad Y h s)

theorem roots_mem : r ∈ roots Y h p s ↔ r ∈ path Y h p ∧ r < p ∧
    dad Y h r = dad Y h s := by
  simp only [roots,List.mem_filter,List.mem_reverse,decide_eq_true_eq,pastMem]
  exact ⟨fun a => ⟨a.1.1,a.1.2,a.2.2⟩,fun a =>
    ⟨⟨a.1,a.2.1⟩,by rw [← a.2.2];exact ptrBound Y h r,a.2.2⟩⟩

theorem roots_order (Y : Rows) (h p s) : (roots Y h p s).Pairwise (· > ·) := by
  have u := ordered Y h p
  rw [pathEnd,List.pairwise_append] at u
  unfold roots
  apply List.Pairwise.sublist List.filter_sublist
  rw [List.pairwise_reverse]
  exact u.1

theorem order_unique {u v : List Nat} (a : u.Pairwise (· > ·)) (b : v.Pairwise (· > ·))
    (e : ∀ x, x ∈ u ↔ x ∈ v) : u = v := by
  induction u generalizing v with
  | nil =>
    symm
    exact List.eq_nil_iff_forall_not_mem.mpr fun x t => List.not_mem_nil ((e x).mpr t)
  | cons x xs ih =>
    have q := (e x).mp List.mem_cons_self
    cases v with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨lo,aa⟩ := List.pairwise_cons.mp a
      obtain ⟨hi,bb⟩ := List.pairwise_cons.mp b
      have eq : x = y := by
        rcases List.mem_cons.mp q with t|t
        · exact t
        have f := hi x t
        rcases List.mem_cons.mp ((e y).mpr List.mem_cons_self) with d|d
        · exact d.symm
        exact False.elim (Nat.lt_asymm f (lo _ d))
      subst y
      refine congrArg (x :: ·) (ih aa bb ?_)
      intro z
      by_cases zx : z = x
      · subst z;exact iff_of_false (fun m => Nat.lt_irrefl x (lo _ m)) (fun m => Nat.lt_irrefl x (hi _ m))
      simpa [zx] using e z

theorem Indexed.path (o : Indexed M Y p) (l : x ≤ p) (j : Nat) :
    Copies.path M (j+1) x = Copies.path Y j x := by
  induction j with
  | zero =>
    have e := Copies.ordered M 1 x
    have f := Copies.ordered Y 0 x
    rw [← List.reverse_inj]
    apply order_unique
    · rw [List.pairwise_reverse];exact e
    · rw [List.pairwise_reverse];exact f
    intro z
    rw [List.mem_reverse,List.mem_reverse,rankIff]
    have r : Copies.path M 0 x = Copies.path Y 0 x := rfl
    refine ⟨fun u => r ▸ u.1,fun u => ⟨r.symm ▸ u,?_⟩⟩
    intro v c d
    rw [o.base _ (Nat.le_trans (pathLimit u) l),o.base _ (Nat.le_trans (pathLimit c) l)]
    exact d
  | succ j ih =>
    change records (M (j+1)) (Copies.path M (j+1) x) = records (Y j) (Copies.path Y j x)
    rw [ih]
    have sub : ∀ (xs : List Nat), (∀ v ∈ xs, v ≤ p) →
        records (M (j+1)) xs = records (Y j) xs := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons v vs k =>
        intro a
        have t : ∀ z ∈ vs, z ≤ p := fun z q => a z (List.mem_cons_of_mem _ q)
        rw [records,records,k t,o.data _ (a _ List.mem_cons_self)]
        have eq : Above (M (j+1)) (Y j v) vs ↔ Above (Y j) (Y j v) vs := by
          unfold Above
          exact forall_congr' fun z => forall_congr' fun q => by rw [o.data _ (t z q)]
        simp only [eq]
    exact sub _ (fun _ m => Nat.le_trans (pathLimit m) l)

theorem Indexed.parent (o : Indexed M Y p) (l : x ≤ p) (j : Nat) :
    dad M (j+1) x = dad Y j x := by rw [dad,dad,o.path l]

theorem Indexed.rootList (o : Indexed M Y p) (g : Solid M p)
    (e : dad Y h p = some s) : bhRoots M (h+1) p s = roots Y h p s := by
  have d := (o.parent (Nat.le_refl _) _).trans e
  have sp := Nat.le_of_lt (dadPath e).2
  apply order_unique (bhRootsOrdered _ _ _ _) (roots_order _ _ _ _)
  intro z
  rw [bhRootsMem,roots_mem]
  constructor
  · intro u
    have l := (u.candidate (g.canon _) d).1
    exact ⟨o.path (Nat.le_refl _) _ ▸ u.2,l,by rw [← o.parent (Nat.le_of_lt l),← o.parent sp];exact u.1⟩
  rintro ⟨a,b,c⟩
  exact ⟨by rw [o.parent (Nat.le_of_lt b),o.parent sp];exact c,by rw [o.path (Nat.le_refl _)];exact a⟩

#print axioms Indexed.rootList
end BHM
