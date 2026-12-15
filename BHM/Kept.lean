import BHM.OldSites

namespace IHMS2.Copies
open Columns Spine Field Letter
variable {M N Y : Rows} {a b c d h i j k m n p q r s t u v w x y z : Nat} {A B C D : Codes}

/-- An infinite extension certificate. -/
structure Kept (M : Rows) : Prop where
  valid : ∀ x, Solid M x
  address : ∀ x, M 0 x = x
  good : ∀ x, GoodAt M x

theorem Repeat.everywhere (rep : Repeat N h r d s)
    (o : Ahead M N (r+d) h) (g : Solid M (r+d)) (lt : N h (r+d) < M h (r+d))
    (old : ∀ x, GoodAt M x) (x : Nat) : GoodAt N x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rcases Nat.lt_trichotomy x (r+d) with l|l|l
    · intro j q e u f
      exact o.inherit (.inl l) g (rep.valid _) lt (old _) e f
    · subst x
      intro j q e u f
      rcases Nat.lt_trichotomy j h with lo|eq|hi
      · exact o.inherit (.inr ⟨rfl,lo⟩) g (rep.valid _) lt (old _) e f
      · subst j
        obtain rfl := e.unique rep.site
        obtain rfl := f.unique rep.main
        rw [rep.ins.traceBase (Nat.le_refl _)]
        exact Loses.irrefl _
      exact rep.above hi e f ih
    have a := rep.step (by omega : r < x-d) (by rw [Nat.sub_add_cancel (by omega)];exact ih)
    rwa [Nat.sub_add_cancel (by omega)] at a

theorem Repeat.numbered (rep : Repeat N h r d s) (pos : 0 < h)
    (base : ∀ x, x ≤ r+d → N 0 x = x) (x : Nat) : N 0 x = x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rcases (Nat.lt_or_ge (r+d) x).symm with l|l
    · exact base _ l
    have pd := rep.ins.pos
    have inc : r ∈ path N (0+1) (x-d) := by
      refine rankIff.mpr ⟨by simp [path];omega,?_⟩
      intro z a b
      have := pathLimit a
      rw [base _ (by omega),ih _ (by omega)]
      exact b
    have e := rep.ins.write 0 (x-d) (by omega)
    rw [Nat.sub_add_cancel (by omega),if_pos ⟨pos,inc⟩,ih (x-d) (by omega),
      base (r+d) (by omega),base r (by omega)] at e
    omega

theorem Kept.roll (g : Kept M) (e : dad M h p = some s)
    (pos : 0 < h) (top : ∀ j, h < j → M j p = 0) (pick : BPicked M h p s r) :
    Kept (Copies.roll M h p r) := by
  have v := g.valid p
  have m := pick.tmp
  have rp := (m.candidate (v.canon h) e).1
  have eq := Nat.add_sub_of_le (Nat.le_of_lt rp)
  have se := rolled v e m
  have site := rollSite v e m
  have rep : Repeat (Copies.roll M h p r) h r (p-r) s :=
    ⟨rollValid v e m,rolling v e m,by rw [eq];exact site,
     by rw [eq];exact isChoice v e se top site.near pick pos⟩
  refine ⟨rep.valid,rep.numbered pos ?_,rep.everywhere ?_ ?_ ?_ g.good⟩
  · rw [eq]
    intro x l
    rcases Nat.lt_or_eq_of_le l with u|u
    · rw [← se.1 _ u,g.address]
    subst x;rw [← se.2 _ pos,g.address]
  · rw [eq];exact se
  · rw [eq];exact v
  rw [eq,rollAt (m.candidate (v.canon h) e),if_neg (Nat.lt_irrefl _),
    m.height (v.canon h) e]
  exact insideRank (dadPath e).1 (memLast _ _ _) (dadPath e).2

#print axioms Kept.roll
end IHMS2.Copies
