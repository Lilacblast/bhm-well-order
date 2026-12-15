import IHMS2.ObservedRange

/- A constant unused row at the top has no larger labels.
Use the same observation argument one final time. The empty extra layer
is only an adapter to the existing Tower interface. -/

namespace IHMS2
universe u v w

namespace Layer
variable {X : Type u} {D : Type v} {K : Type w} (A : Layer X D K)

structure FinalRow : Prop where
  facts : ∀ k, A.obs.Facts (A.colors.slice A.actual k)
  direct : ∀ ⦃x y⦄, A.actual x → A.child x y → A.obs.step x y

theorem finalSound (bound : A.FinalRow) (recover : A.Recover) : A.Sound := by
  apply A.colors.merge
  intro k
  apply A.obs.localRecovery (bound.facts k)
  intro f m good
  apply recover f (fun i => A.inside (m i).1)
  exact good.mono (fun _ ⟨i,edge⟩ => ⟨i,bound.direct (m i).1 edge⟩)

def emptyRow : Layer X D K := { A with
  actual := fun _ => False
  domain := fun _ => False
  inside := fun _ h => h }

theorem emptyTop : A.emptyRow.Top :=
  ⟨fun _ _ h => False.elim h,fun _ _ h => False.elim h,fun _ _ h => False.elim h⟩

theorem emptyUp : A.Up A.emptyRow :=
  ⟨fun _ h => False.elim h,fun _ _ v => v,fun _ h => False.elim (h 0)⟩

theorem emptyDown (bound : A.FinalRow) : A.Down A.emptyRow := by
  refine ⟨bound.facts,?_⟩
  intro k f m
  refine ⟨fun _ => False,?_,?_⟩
  · refine ⟨?_,fun _ _ _ a => False.elim a.1,fun _ _ a => False.elim (a 0).1⟩
    intro c
    refine ⟨?_,?_,?_,?_,fun _ _ h => False.elim h.1⟩
    · intro n g atN
      obtain ⟨x,_⟩ := atN 0
      exact False.elim x.property.1
    · intro x; exact False.elim x.property.1
    · intro x; exact False.elim x.property.1
    intro g; exact False.elim (g 0).property.1
  rintro _ ⟨i,edge⟩
  exact .inr (.inl ⟨i,bound.direct (m i).1 edge⟩)

#print axioms finalSound
#print axioms emptyDown

end Layer

namespace Tower

def byObservation {T X : Type u} {D : Type v} {K : Type w} {V : T → T → Prop} {family : T → Prop}
    (L : Nat → Layer X D K) (m : Nat)
    (bottom : (L 0).Bottom)
    (up : ∀ i, i < m → (L i).Up (L (i+1)))
    (down : ∀ i, i < m → (L i).Down (L (i+1)))
    (final : (L m).FinalRow) (roots : T → List X)
    (actual : ∀ t, family t → ∀ x ∈ roots t, (L 0).actual x)
    (sorted : ∀ t, family t → Seq.Nonincreasing (L 0).obs.V (roots t))
    (reflect : ∀ s t, family s → family t → Seq.WeakWord (L 0).obs.V (roots s) (roots t) → V s t) :
    Tower V family X D K := by
  let layers i := if i ≤ m then L i else (L m).emptyRow
  have lo (i : Nat) (le : i ≤ m) : layers i = L i := if_pos le
  have hi : layers (m+1) = (L m).emptyRow := if_neg (by omega)
  refine ⟨layers,m+1,?_,?_,?_,?_,roots,?_,?_,?_⟩
  · rw [lo _ (Nat.zero_le m)]; exact bottom
  · intro i l
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with a|a
    · rw [lo _ (Nat.le_of_lt a),lo _ a]; exact up _ a
    subst i; rw [lo _ (Nat.le_refl _),hi]; exact Layer.emptyUp _
  · intro i l
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with a|a
    · rw [lo _ (Nat.le_of_lt a),lo _ a]; exact down _ a
    subst i; rw [lo _ (Nat.le_refl _),hi]; exact Layer.emptyDown _ final
  · rw [hi]; exact Layer.emptyTop _
  · rw [lo _ (Nat.zero_le m)]; exact actual
  · rw [lo _ (Nat.zero_le m)]; exact sorted
  rw [lo _ (Nat.zero_le m)]; exact reflect

#print axioms byObservation

end Tower

namespace Copies

variable {M : Rows} {p r x h w : Nat} {b : Nat → Nat}

def ZeroAbove (M : Rows) (w h : Nat) := ∀ y, y < w → ∀ j, h ≤ j → M j y = 0

theorem unusedComponent (low : ZeroAbove M w h) (fit : p < w)
    (m : x ∈ path M h p) : Component M h x p := by
  have l := Nat.lt_of_le_of_lt (pathLimit m) fit
  refine ⟨m,by rw [low x l _ (Nat.le_refl _),low p fit _ (Nat.le_refl _)],?_,?_⟩
  · intro j a; rw [low x l j (by omega),low p fit j (by omega)]
  intro y _ _; rw [low x l h (Nat.le_refl _)]; exact Nat.zero_le _

theorem unusedObserve (low : ZeroAbove M w h) (fit : x < w)
    (edge : past M h x = path M h r) : Observe M h r x := by
  have m : r ∈ past M h x := by rw [edge]; exact memLast _ _ _
  obtain ⟨n,l⟩ := pastMem.mp m
  refine ⟨unusedComponent low fit n,l,?_⟩
  intro y v lt
  rw [edge] at v
  exact False.elim (Nat.not_le_of_lt lt (pathLimit v))

theorem topRange (g : Source M w b) (low : ZeroAbove M w h) (ph : 0 < h) (fit : p < w)
    (edge : past M h x = path M h r) (m : x ∈ past M h p)
    (bound : ∀ y ∈ past M h p, x ≤ y → ¬ ConeLT M h b y r) :
    ConeLT M h b p x := by
  obtain ⟨n,l⟩ := pastMem.mp m
  exact observationRange g ph fit (unusedObserve low (Nat.lt_trans l fit) edge)
    (unusedComponent low fit n) l (fun y a d _ => bound y a d)

#print axioms topRange

end Copies
end IHMS2
