import IHMS2.HigherSign

namespace IHMS2.Marked
open Copies Spine Field Letter

variable {T U V : Sheet} {x y z r s h i j v k w t : Nat}

/-- All rows below i agree, and every field on D_(i-1)(w) agrees. -/
structure Protected (T U : Sheet) (i w : Nat) : Prop where
  below : ∀ a b, a < i → U a b = T a b
  inside : ∀ a b, w ∈ path (keys T) i b → U a b = T a b

theorem Protected.low (b : Protected T U i w) (l : j ≤ i) (z) :
    path (keys U) j z = path (keys T) j z :=
  pathEq (fun a u v _ => congrArg key (b.below a v (Nat.lt_of_lt_of_le u l)))

theorem Protected.keep (b : Protected T U i w) (l : i ≤ j)
    (a : w ∈ path (keys T) i x) :
    x ∈ path (keys U) j z ↔ x ∈ path (keys T) j z := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le l with d|d
    · have m : i ≤ j := by omega
      have inside (v) (g : x ∈ path (keys T) j z) (p : x < v)
          (u : v ∈ path (keys U) j z ∨ v ∈ path (keys T) j z) :
          w ∈ path (keys T) i v := by
        have q : v ∈ path (keys T) i z := by
          rcases u with t|t
          · rw [← b.low (Nat.le_refl i)];exact priorRows t m
          exact priorRows t m
        exact transit a (comparable (priorRows g m) q (Nat.le_of_lt p))
      have rise (_g : x ∈ path (keys T) j z) (v) (_p : x < v)
          (q : w ∈ path (keys T) i v) :
          keys U j x < keys U j v ↔ keys T j x < keys T j v := by
        simp only [keys,b.inside _ _ q,b.inside _ _ a]
      constructor
      · intro u
        have g := (ih m a).mp (mem_of_records u)
        apply keepRoot g
        intro v f p
        have q := inside v g p (.inr f)
        exact (rise g v p q).mp (insideRank u ((ih m q).mpr f) p)
      intro u
      have g : x ∈ path (keys T) j z := mem_of_records u
      apply keepRoot ((ih m a).mpr g)
      intro v f p
      have q := inside v g p (.inl f)
      exact (rise g v p q).mpr (insideRank u ((ih m q).mp f) p)
    exact (b.low (Nat.le_of_eq d.symm) z) ▸ Iff.rfl

theorem Protected.gateEq (b : Protected T U i w)
    (a : w ∈ path (keys T) i x) :
    gate (keys U) j x z ↔ gate (keys T) j x z := by
  rcases Nat.lt_or_ge j i with d|d
  · simp only [gate,b.low (Nat.le_of_lt d),keys,b.below _ _ d]
  rcases Nat.lt_trichotomy x z with l|e|l
  · by_cases g : x ∈ path (keys T) j z
    · have keyX : keys U j x = keys T j x := congrArg key (b.inside _ _ a)
      have keyV (v) (m : v ∈ path (keys T) j z) (p : x < v) :
          keys U j v = keys T j v ∧ w ∈ path (keys T) i v := by
        have q := transit a (comparable (priorRows g d) (priorRows m d) (Nat.le_of_lt p))
        exact ⟨congrArg key (b.inside _ _ q),q⟩
      constructor
      · intro q
        refine ⟨g,?_⟩
        intro v m p u
        have f := keyV v m p
        rw [← keyX,← f.1]
        exact q.2 _ ((b.keep d f.2).mpr m) p u
      intro q
      refine ⟨(b.keep d a).mpr g,?_⟩
      intro v m p u
      have f : v ∈ path (keys T) i z := by
        rw [← b.low (Nat.le_refl i)];exact priorRows m d
      have e := transit a (comparable (priorRows g d) f (Nat.le_of_lt p))
      have c := (b.keep d e).mp m
      rw [keyX,(keyV v c p).1]
      exact q.2 v c p u
    simp [gate,g,mt (b.keep d a).mp g]
  · subst z
    exact ⟨fun _ => ⟨memLast _ _ _,fun _ _ p q => False.elim (by omega)⟩,
      fun _ => ⟨memLast _ _ _,fun _ _ p q => False.elim (by omega)⟩⟩
  simp [gate,show x ∉ path (keys U) j z from fun m => Nat.not_le_of_lt l (pathLimit m),
    show x ∉ path (keys T) j z from fun m => Nat.not_le_of_lt l (pathLimit m)]

#print axioms Protected.gateEq

theorem Protected.codeEq (b : Protected T U i w)
    (a : w ∈ path (keys T) i x) (m : U j (x+t) = T j (x+t)) :
    code U k x j t = code T k x j t := by
  by_cases g : gate (keys T) j x (x+t)
  · simp [code,g,(b.gateEq a).mpr g,b.inside j x a,m]
  simp [code,g,mt (b.gateEq a).mp g,m]

theorem Protected.out (b : Protected T U i w)
    (a : w ∈ path (keys T) i x) (d : i ≤ j)
    (no : w ∉ path (keys T) i (x+t)) :
    code U k x j t = U j (x+t) ∧ code T k x j t = T j (x+t) := by
  have p : 0 < t := Nat.pos_of_ne_zero (by intro f;subst t;exact no a)
  have f : x ∉ path (keys T) j (x+t) := fun q => no (transit a (priorRows q d))
  exact ⟨outsideRaw (mt (b.keep d a).mp f) p,outsideRaw f p⟩

theorem Outside.recur (e : Outside (keys T) i x y t) (l : x ≤ y) (d : i ≤ j)
    (same : ∀ p, p < j → EqualRow T k p x y t) :
    Outside (keys T) j x y t := by
  induction j with
  | zero => have := Nat.eq_zero_of_le_zero d;subst i;exact e
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le d with a|a
    · exact (ih (by omega) (fun p f => same p (by omega))).later l (same _ (by omega))
    subst i;exact e

/-- Abstract description after an arbitrary common unmasking on
D_(i-1)(w). Only the complementary positions see the outer change. -/
structure Remap (T U : Sheet) (h i r s w : Nat) : Prop extends Protected T U i w where
  le : i ≤ h
  stem : r < w
  other : ∀ j z, j ≠ h → U j z = T j z
  away : ∀ z, w ∉ path (keys T) i z → U h z = move T h r s h z

theorem Remap.sign (b : Remap T U h i r s w) (orig : plain T) (stock : stocked T s)
    (a : w ∈ path (keys T) i x) (lo : i ≤ k)
    (ax : regular T k x) (ay : regular T k y) (rel : x ∈ path (keys T) k y) :
    Exact (code U k x) (code U k y) (code T k x) (code T k y) := by
  have v := transit a (priorRows rel lo)
  intro t j q
  by_cases e : j = h
  · subst j
    have l := pathLimit rel
    have same := earlierRows q
    have al := align orig lo ax ay rel (fun _ m => same _ (Nat.lt_of_lt_of_le m b.le))
    have inside (f : w ∈ path (keys T) i (x+t)) (g : w ∈ path (keys T) i (y+t)) :
        Agrees (code U k x h t) (code U k y h t) (code T k x h t) (code T k y h t) := by
      rw [b.codeEq a (b.inside h _ f),b.codeEq v (b.inside h _ g)]
      exact ⟨Iff.rfl,Iff.rfl⟩
    rcases al with ⟨list,m,n⟩|ext
    · exact inside (transit a m.on) (transit v n.on)
    have common := onExit l (pathLimit a) ext
    by_cases m : w ∈ path (keys T) i (x+t)
    · exact inside m (common.mp m)
    have n := mt common.mpr m
    have rp := Nat.lt_of_lt_of_le b.stem (pathLimit a)
    have o := b.out (k:=k) a b.le m
    have p := b.out (k:=k) v b.le n
    have g := (ext.recur l b.le same).sameGate (k:=k) (Nat.le_of_lt rp) l (fun _ f => q.1 _ f _)
    rw [o.1,o.2,p.1,p.2,b.away _ m,b.away _ n]
    exact sameShift orig stock (by omega) (by omega) g
  rw [b.codeEq a (b.other j _ e),b.codeEq v (b.other j _ e)]
  exact ⟨Iff.rfl,Iff.rfl⟩

#print axioms Remap.sign

end IHMS2.Marked
