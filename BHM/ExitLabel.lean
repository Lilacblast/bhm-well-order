import BHM.RootLabel

namespace IHMS2.Real
open Supply Marked Copies Link Cell

variable {P Q R : Site} {T : Canvas} {x y z w h i k j m n : Nat} {a b : Rank} {A : Group}

def Child (h : Nat) (P Q : Site) :=
  ∃ x, P.on h x ∧ Edge (cols P.T) h P.r x ∧ Draw h (P.atPos x) Q

theorem Draw.key (d : Draw h (P.atPos x) Q) :
    cols P.T h x = cols Q.T h Q.r := by
  unfold cols;rw [← d.column (Nat.le_refl _ )];rfl

theorem edgeExit (e : Edge (cols P.T) h P.r x) (l : x < P.E.n) : P.exit h x := by
  refine ⟨e.2.1,l,e.1,?_⟩
  intro v t a b
  exact False.elim (Nat.ne_of_gt a (e.2.2 v ⟨t,Nat.le_of_lt a⟩ b))

theorem Site.exit.same (e : P.exit h x) (n : cols P.T h x = cols P.T h P.r) :
    SameLevel (cols P.T) h P.r x := by
  refine ⟨e.2.2.1,n.symm,?_⟩
  intro z q l
  rcases Nat.eq_or_lt_of_le l with rfl|l
  · exact Nat.le_refl _
  rcases Nat.eq_or_lt_of_le (pathLimit q) with rfl|d
  · exact Nat.le_of_eq n.symm
  exact Nat.le_of_lt (e.2.2.2 z q l d)

theorem Site.exit.firstPoint (e : P.exit h x) (v : Point h P x) : Entry h P x := by
  refine ⟨v,?_⟩
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro y g
  obtain ⟨u,l,r⟩ := inPrev.mp g
  exact Nat.ne_of_lt (e.2.2.2 _ r u.1 l) u.2.2.1.2.1

theorem atHeight (d : Level h P) (q : Draw h (P.atPos x) Q)
    (e : P.exit h x) (same : cols P.T h x = cols P.T h P.r) :
    Step h P Q := by
  have onX := e.on d.geo.first.2.2
  exact ⟨d,x,e.firstPoint ⟨e.1,onX,⟨e.same same⟩⟩,q⟩

theorem underHeight (d : Level h P) (q : Draw h (P.atPos x) Q) (w : P.E.m = m)
    (p : 0 < cols P.T h P.r) (lt : cols P.T h x < cols P.T h P.r) :
    smaller (shade m h Q) (shade m h P) := by
  have l : h < m := by
    apply Nat.lt_of_not_ge;intro g
    have a := d.geo.pad (w.symm ▸ g) x
    have b := d.geo.pad (w.symm ▸ g) P.r
    simp [cols,a,b] at lt
  unfold smaller
  rw [q.1.geo.shadeEq (q.width.trans w),d.geo.shadeEq w]
  apply lineLess (j:=h) (by omega) (by omega)
  · intro i _ v;exact (q.1.geo.base v).trans (d.geo.base v).symm
  obtain ⟨n,e⟩ := byNumber p
  rw [q.column (Nat.le_refl _),Real.column,e]
  unfold cols at lt;rw [e] at lt
  cases c : P.T h x <;> simp_all only [earlierCell, c] <;> omega

theorem notHigher (d : Level h P) (q : Draw h (P.atPos x) Q) (w : P.E.m = m)
    (p : 0 < cols P.T h P.r) (e : P.exit h x)
    (u : cols P.T h x ≤ cols P.T h P.r) :
    Step h P Q ∨ smaller (shade m h Q) (shade m h P) := by
  rcases Nat.lt_or_eq_of_le u with t|t
  · exact .inr (underHeight d q w p t)
  exact .inl (atHeight d q e t)

#print axioms notHigher
end IHMS2.Real
