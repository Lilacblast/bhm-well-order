import BHM.MenuPayment

namespace IHMS2.Marked
open Copies Spine Field Letter Link

variable {D : Registry} {E : Layout} {T U : Sheet} {x y z r s h i j v k w t n m a b p d : Nat}

/-- Finite registry instance of the row-by-row conditions. The
numbering, subtree lengths and row count stay fixed throughout. -/
structure Stage (D : Registry) (E : Layout) (T : Sheet) (a h r : Nat) : Prop where
  origin : plain T
  bound : stocked T a
  pad : blank T E.m
  fit : r < E.n
  low : 0 < h
  high : h ≤ E.m
  positive : Positive E T h r
  sorted : Siblings E T r
  laws : ∀ i, 0 < i → i < h → Law E T i (support E T (i+1) r)
  paid : ∀ i, 0 < i → i < h → Due D E T a i r

theorem stocked.higher (u : stocked T a) (l : a ≤ b) : stocked T b := by
  intro j x;have q := u j x
  cases e : T j x <;> simp [e,old] at q ⊢ <;> omega

theorem Stage.reg (f : Stage D E T a h r) : regular T h r := by
  intro j l
  simp [keys,f.positive.base _ l,key]

theorem Stage.active (f : Stage D E T a h r) : support E T h r r :=
  ⟨f.reg,memLast _ _ _,f.fit⟩

theorem Stage.small (f : Stage D E T a h r) (l : 0 < k) (b : k ≤ h) :
    Stage D E T a k r := by
  have sub : ∀ j, j < k → j < h := fun _ d => Nat.lt_of_lt_of_le d b
  exact ⟨f.origin,f.bound,f.pad,f.fit,l,Nat.le_trans b f.high,
    ⟨fun j d => f.positive.base j (sub j d),fun j d => f.positive.interior j (sub j d)⟩,
    f.sorted, fun i p d => f.laws i p (sub _ d),fun i p d => f.paid i p (sub _ d)⟩

theorem Stage.lift (f : Stage D E T a h r) (hi : h < E.m)
    (base : regular T (h+1) r) (next : Law E T h (support E T (h+1) r))
    (old : Due D E T a h r) (fresh : FreshDue D E T a h r s) (le : a ≤ s) :
    Stage D E (move T h r s) (s+1) (h+1) r ∧
      Fits E.m (h+1) s (env E T a) (env E (move T h r s) (s+1)) r := by
  have b := f.bound.higher le
  have up := stamp (h:=h) (r:=r) f.origin b
  have after : a ≤ s+1 := by omega
  refine ⟨⟨up.1,up.2,f.pad.moveBlank hi,f.fit,by omega,hi,f.positive.next (base _ (by omega)),
    lowerSiblings f.origin b f.pad f.low hi base f.sorted,?_,?_⟩,?_⟩
  · intro i p d
    apply moveLaw f.origin b f.pad (Nat.le_of_lt_succ d) hi base
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ d) with l|l
    · exact f.laws i p l
    subst i;exact next
  · intro i p d
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ d) with l|l
    · exact lowerDue (f.paid i p l) l hi f.origin b f.pad
        (fun j u => base j (by omega)) after
    subst i
    exact currentDue old fresh hi f.origin b f.pad base after
  exact promote f.origin b f.pad f.positive.base ⟨base,memLast _ _ _,f.fit⟩ le (Nat.le_succ s)

theorem Stage.subSorted (f : Stage D E T a h r) (p : support E T 1 r x) :
    Siblings E T x := by
  intro u v d e
  exact f.sorted ⟨p.1,transit p.2.1 d.2.1,d.2.2⟩ ⟨p.1,transit p.2.1 e.2.1,e.2.2⟩

#print axioms Stage.lift

theorem Stage.first (f : Stage D E T a h r) (p : support E T 1 r x) (le : a ≤ s) :
    Stage D E (move T 0 x s) (s+1) 1 x ∧
      Fits E.m 1 s (env E T a) (env E (move T 0 x s) (s+1)) x := by
  have q := f.bound.higher le
  have b := stamp (r:=x) (h:=0) f.origin q
  have hi := Nat.lt_of_lt_of_le f.low f.high
  have v := startRel p.next f.origin q f.pad
  exact ⟨⟨b.1,b.2,f.pad.moveBlank hi,p.2.2,Nat.zero_lt_succ _,hi,v.1,
    startSiblings f.origin q f.pad hi p.next.1 (f.subSorted p),
    fun _ _ _ => False.elim (by omega),fun _ _ _ => False.elim (by omega)⟩,
    le,Nat.le_succ _,fun _ _ => rfl,v.2⟩

theorem inheritRegular (f : Fits E.m h s (env E T a) (env E U b) x)
    (le : h < E.m) (u : support E T (h+1) r x) : regular U (h+1) x := by
  have d : Rel E.m h s (tree E T) (tree E U) x := f.2.2.2
  have q := (d.tests empty (noneAllowed _ _) x d.root _ (Nat.le_succ h) le).supp
  have g : support E T (h+1) x = support E U (h+1) x := by
    simpa only [tree,zeroMask,view] using q
  exact (show support E U (h+1) x x from g ▸ u.next).1

theorem raiseOver (f : Stage D E T a (h+1) r) (u : support E T (h+1) r x)
    (g : Stage D E U b h x) (d : Fits E.m h s (env E T a) (env E U b) x)
    (fresh : FreshDue D E U b h x t) (le : b ≤ t) :
    Stage D E (move U h x t) (t+1) (h+1) x ∧
      Fits E.m (h+1) s (env E T a) (env E (move U h x t) (t+1)) x := by
  have high := f.high
  have law := inheritLaw d high u (f.laws h g.low (by omega))
  have due := inheritDue d g.high u (f.paid h g.low (by omega))
  obtain ⟨st,c⟩ := g.lift high (inheritRegular d high u) law due fresh le
  have freshT := freshTree (E:=E) (h:=h) (x:=x) (f.bound.higher d.1)
  exact ⟨st,d.raise c (nestedTree _ _) high freshT⟩

/-- This assumption is local. One registry entry must be available
above the current floor for the exits of a single intermediate term. -/
def Available (D : Registry) (E : Layout) :=
  ∀ (T : Sheet) a h r, Stage D E T a h r → h < E.m →
    ∃ s, a ≤ s ∧ FreshDue D E T a h r s

theorem projected (supply : Available D E) (f : Stage D E T a h r)
    (p : support E T h r x) (le : a ≤ s) :
    ∃ U b, Stage D E U b h x ∧ Fits E.m h s (env E T a) (env E U b) x := by
  induction h with
  | zero => exact False.elim (Nat.lt_irrefl _ f.low)
  | succ h ih =>
    rcases Nat.eq_zero_or_pos h with l|l
    · subst h;exact ⟨_,_,f.first p le⟩
    obtain ⟨U,b,g,d⟩ := ih (f.small l (Nat.le_succ _)) (p.lower (Nat.le_succ _))
    obtain ⟨t,m,n⟩ := supply U b h x g f.high
    exact ⟨_,_,raiseOver f p g d n m⟩

#print axioms raiseOver
#print axioms projected

end IHMS2.Marked
