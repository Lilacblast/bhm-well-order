import IHMS2.ConcreteLink

namespace IHMS2.Marked
open Copies Spine Field Letter Link

variable {E : Layout} {R : Rows} {T U : Sheet} {x y z r s h i j v k w t n m a b p : Nat}

def SameLevel (R : Rows) (k x y : Nat) :=
  x ∈ path R k y ∧ R k x = R k y ∧ ∀ v ∈ path R k y, x ≤ v → R k x ≤ R k v

theorem SameLevel.pastEq (a : SameLevel R k x y) :
    past R (k+1) x = past R (k+1) y := by
  rcases Nat.lt_or_eq_of_le (pathLimit a.1) with l|l
  · obtain ⟨t,g⟩ := pastPair (pastMem.mpr ⟨a.1,l⟩)
    have e : past R k y = past R k x ++ x::t := by
      rw [g,pathEnd R k x,List.append_assoc,List.singleton_append]
    have hi : WeakAbove (R k) (R k y) (x::t) := by
      intro u m
      rw [← a.2.1]
      rcases List.mem_cons.mp m with m|m
      · subst u;exact Nat.le_refl _
      have pw := ordered R k y
      rw [pathEnd R k y,g,List.pairwise_append,List.pairwise_append] at pw
      exact a.2.2 _ ((pastMem.mp (g.symm ▸ List.mem_append_right _ m)).1)
        (Nat.le_of_lt (pw.1.2.2 _ (memLast _ _ _) _ m))
    unfold past
    rw [path,path,pathEnd R k x,pathEnd R k y,e,
      eraseBlock _ _ y [] hi,beforeEnd,beforeEnd,a.2.1,List.dropLast_concat,List.dropLast_concat]
  subst x;rfl

theorem SameLevel.dadEq (a : SameLevel R k x y) : dad R k x = dad R k y :=
  congrArg List.getLast? a.pastEq

theorem centerSign (orig : plain T) (b : stocked T s)
    (ax : regular T h x) (ay : regular T h y)
    (ux : r ∈ path (keys T) (h+1) x) (uy : r ∈ path (keys T) (h+1) y)
    (rel : x ∈ path (keys T) h y) (lt : r < x) :
    Exact (code (move T h r s) h x) (code (move T h r s) h y) (code T h x) (code T h y) := by
  intro t j q
  rcases Nat.lt_trichotomy j h with l|e|l
  · simp [moveLow l]
  · subst j
    have le := pathLimit rel
    have eq (i) (l : i < t) : keys T h (x+i) = keys T h (y+i) := by
      have f := q.1 i l h
      rw [rawGE (Nat.le_refl h),rawGE (Nat.le_refl h)] at f
      exact congrArg key f
    have g : gate (keys T) h r (x+t) ↔ gate (keys T) h r (y+t) := by
      by_cases z : t = 0
      · subst t
        exact iff_of_true ((gateIff (l:=lt)).mp ux).1
          ((gateIff (l:=show r < y by omega)).mp uy).1
      rcases align orig (Nat.le_refl _) ax ay rel (earlierRows q) with ⟨list,lx,ly⟩|out
      · have p := Nat.pos_of_ne_zero z
        rw [lx.outer ux p,ly.outer uy p]
        exact forall_congr' (fun v => forall_congr' (fun _ =>
          forall_congr' (fun d => by rw [eq v d])))
      exact out.sameGate (k:=h) (Nat.le_of_lt lt) le (fun _ d => q.1 _ d _)
    simp only [rawGE (Nat.le_refl h)]
    exact sameShift orig b (by omega) (by omega) g
  simp [rawGE (Nat.le_of_lt l),move,Nat.ne_of_gt l]

#print axioms SameLevel.pastEq
#print axioms centerSign

/-- A same-height return, tested before any label or cone hypothesis. -/
theorem returnExact (orig : plain T) (stock : stocked T s) (l : k ≤ h)
    (ax : support E T (k+1) r x) (ay : support E T (k+1) r y)
    (m : SameLevel (keys T) k x y) :
    Exact (code (move T h r s) k x) (code (move T h r s) k y) (code T k x) (code T k y) := by
  rcases Nat.lt_or_eq_of_le (pathLimit ax.2.1) with p|p
  · have ux := (ax.lower (Nat.le_succ _)).next.1
    have uy := (ay.lower (Nat.le_succ _)).next.1
    rcases Nat.lt_or_eq_of_le l with e|e
    · exact lowerSign orig stock ux uy m.1 m.pastEq p e
    subst h
    exact centerSign orig stock ux uy ax.2.1 ay.2.1 m.1 p
  subst x
  rcases Nat.lt_or_eq_of_le (pathLimit ay.2.1) with v|v
  · exact False.elim (Nat.ne_of_lt (insideRank ay.2.1 (memLast _ _ _) v) m.2.1)
  subst y;intro _ _ _;simp [show ∀ a, ¬ Field.lt a a from fun _ b => apart _ _ b rfl]

def TailSame (T : Sheet) (k x y : Nat) := ∀ j, k < j → T j x = T j y

def TailFalls (T : Sheet) (k x y : Nat) :=
  ∀ j, k < j → (∀ v, k < v → v < j → T v x = T v y) → ¬ lt (T j x) (T j y)

theorem tailByExact (e : Exact (code U k x) (code U k y) (code T k x) (code T k y))
    (u : U k x = U k y) (v : T k x = T k y) :
    (TailSame U k x y ↔ TailSame T k x y) ∧ (TailFalls U k x y ↔ TailFalls T k x y) := by
  have turn {A B : Sheet} (p : Exact (code B k x) (code B k y) (code A k x) (code A k y))
      (a : A k x = A k y) (j) (l : k < j) (d : ∀ w, k < w → w < j → A w x = A w y) :
      Agrees (B j x) (B j y) (A j x) (A j y) := by
    have prefixOk : EarlierCode (code A k x) (code A k y) 0 j := by
      refine ⟨fun _ h => False.elim (by omega),?_⟩
      intro z m
      rcases Nat.lt_trichotomy z k with g|g|g
      · simp [code,g]
      · subst z;simpa [code] using a
      simpa [code,Nat.not_lt_of_ge (Nat.le_of_lt g)] using d _ g m
    simpa [code,Nat.not_lt_of_ge (Nat.le_of_lt l),Agrees] using p 0 j prefixOk
  constructor
  · exact ⟨fun f j l => (turn e.back u j l (fun j m _ => f j m)).1.mpr (f j l),
      fun f j l => (turn e v j l (fun j m _ => f j m)).1.mpr (f j l)⟩
  constructor
  · intro f j l d g
    have p : ∀ z, k < z → z < j → U z x = U z y := fun z a b =>
      (turn e v z a (fun z' a' b' => d z' a' (Nat.lt_trans b' b))).1.mpr (d z a b)
    exact f j l p ((turn e v j l d).2.mpr g)
  intro f j l d g
  have p : ∀ z, k < z → z < j → T z x = T z y := fun z a b =>
    (turn e.back u z a (fun z' a' b' => d z' a' (Nat.lt_trans b' b))).1.mpr (d z a b)
  exact f j l p ((turn e.back u j l d).2.mpr g)

#print axioms returnExact
#print axioms tailByExact

theorem pairedNum (a : 0 < keys T k x) (b : 0 < keys T k y)
    (c : keys T k x = keys T k y) : T k x = T k y := by
  unfold keys at a b c
  cases ex : T k x <;> cases ey : T k y <;> simp [ex,ey,key] at a b c ⊢
  exact c

theorem shiftAmount (a : support E T (k+1) r x) (le : k ≤ h) :
    keys (move T h r s) k x + (if k = h then level (T k r) else 0) = keys T k x ∧
      0 < keys (move T h r s) k x := by
  rcases Nat.lt_or_eq_of_le le with e|e
  · simpa [keys,move,Nat.ne_of_lt e] using a.next.1 k (Nat.lt_succ_self _)
  subst h
  obtain ⟨e,l,u⟩ := onOrdinary (s:=s) a.2.1 (a.1 k (by omega))
  unfold keys
  rw [u]
  conv => lhs;rhs;rw [e]
  simp [key]
  omega

theorem supportKept (pos : regular T (h+1) r) (l : k ≤ h) :
    support E (move T h r s) (k+1) r = support E T (k+1) r := by
  funext z;apply propext
  rcases Nat.lt_or_eq_of_le l with f|f
  · unfold support
    rw [moveKept f,regularSame (U:=move T h r s) (T:=T) (by
      intro j l;simp [move,show j ≠ h by omega])]
  subst k
  unfold support
  rw [sameRegular (pos h (by omega)) (memLast _ _ _),keepActive (memLast _ _ _) (pos h (by omega))]

#print axioms shiftAmount
#print axioms supportKept

end IHMS2.Marked
