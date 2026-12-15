import IHMS2.RibbonOrder

namespace IHMS2.Marked
open Copies Spine Field Letter Link

/-- All addresses share the numbering of the containing preorder.
Only y < n is available as an endpoint. len records the length of the
complete subtree at each physical address. -/
structure Layout where
  m : Nat
  n : Nat
  len : Nat → Nat

variable {E : Layout} {T U : Sheet} {x y z r s h i j v k w t n m a b p : Nat}
  {mask : Mask Nat}

def support (E : Layout) (T : Sheet) (k x y : Nat) :=
  regular T k x ∧ x ∈ path (keys T) k y ∧ y < E.n

noncomputable def view (E : Layout) (T : Sheet) : View Nat where
  field x j := T j x
  sup := support E T
  cone k x := ribbon (code T k x) E.m (E.len x)

noncomputable def tree (E : Layout) (T : Sheet) : Tree Nat :=
  fun mask => view E (unveil T mask)

noncomputable def env (E : Layout) (T : Sheet) (floor : Nat) : Context Nat where
  tree := tree E T
  shape x := (List.range (E.len x)).map (x+·)
  floor := floor

theorem onTree : On (tree E T) x k y ↔ support E T k x y := by
  simp [On,tree,zeroMask,view]

theorem support.self (p : support E T k x y) : support E T k x x :=
  ⟨p.1,memLast _ _ _,Nat.lt_of_le_of_lt (pathLimit p.2.1) p.2.2⟩

theorem support.lower (p : support E T k x y) (l : i ≤ k) :
    support E T i x y :=
  ⟨fun j d => p.1 j (Nat.lt_of_lt_of_le d l),priorRows p.2.1 l,p.2.2⟩

theorem support.next (p : support E T k x y) :
    support E T k y y := ⟨regularOf p.1 p.2.1,memLast _ _ _,p.2.2⟩

theorem regularSame (q : ∀ j, j < k → U j x = T j x) :
    regular U k x ↔ regular T k x := by
  constructor
  · intro g j l;have d := g j l;unfold keys at d;rw [q j l] at d;exact d
  intro g j l;unfold keys;rw [q j l];exact g j l

theorem fixedSupport (ok : ∀ ⦃v j⦄, mask v j → i ≤ j) :
    support E (unveil T mask) i = support E T i := by
  funext x y
  apply propext
  unfold support
  rw [unveilPath ok (Nat.le_refl _),regularSame (fun _ l => unveilLow ok l)]

theorem nestedTree (E : Layout) (T : Sheet) : Nested (tree E T) := by
  constructor
  · intro u v w h a b
    have p := onTree.mp a
    have q := onTree.mp b
    exact onTree.mpr ⟨p.1,transit p.2.1 q.2.1,q.2.2⟩
  · intro u v h q;exact onTree.mpr ((onTree.mp q).lower (Nat.le_succ h))
  intro u h a ok
  change support E (unveil T a) h = support E (unveil T empty) h
  rw [zeroMask]
  exact fixedSupport (fun _ _ b => (ok b).2)

theorem nestedUntag (E : Layout) (T : Sheet) (a : Mask Nat) :
    Nested (untag (tree E T) a) := by
  have e : untag (tree E T) a = tree E (unveil T a) := by
    funext b;simp only [tree,untag,unveilJoin]
  rw [e];exact nestedTree E _

theorem freshTree (u : stocked T s) : Fresh E.m h s (tree E T) x := by
  intro a _ y _ k _ _ _
  exact everyOld u a _ _ _ _

theorem ExactSame (pos : 0 < E.m) (lo : k ≤ E.m)
    (p : blank T E.m) (q : blank U E.m)
    (e : Exact (code U k x) (code U k y) (code T k x) (code T k y)) :
    Same (view E T) (view E U) k x y :=
  ribbonPair pos (p.pad lo) (p.pad lo) (q.pad lo) (q.pad lo) e.back _ _

#print axioms nestedTree
#print axioms ExactSame

theorem sameRegular (p : 0 < keys T h r) (q : r ∈ path (keys T) (h+1) x) :
    regular (move T h r s) k x ↔ regular T k x := by
  have a := onOrdinary (s:=s) q p
  have b := Nat.lt_of_lt_of_le p (baseLe q)
  constructor
  · intro f j l
    by_cases e : j = h
    · subst j;exact b
    simpa [keys,move,e] using f j l
  intro f j l
  by_cases e : j = h
  · subst j;simp only [keys,a.2.2,key];omega
  simpa [keys,move,e] using f j l

theorem atSupport (p : support E T (h+1) r x) (lo : h < k) :
    support E T k x = support E (move T h r s) k x := by
  funext z;apply propext
  have u := p.1 h (Nat.lt_succ_self _)
  unfold support;rw [sameRegular u p.2.1,(keepAll u lo p.2.1).1]

theorem atMark (p : support E T (h+1) r x)
    (orig : plain T) (b : stocked T s) (q : blank T E.m)
    (lo : h < k) (hi : k ≤ E.m) :
    AtLevel E.m (h+1) s (view E T) (view E (move T h r s)) k x := by
  have pos : 0 < E.m := by omega
  refine ⟨atSupport p lo,?_,?_⟩
  · intro _
    exact shortMove p.1 orig b p.2.1 lo pos _
  intro y g
  change support E T k x y at g
  exact ExactSame pos hi q (q.moveBlank (by omega))
    (higherSign orig b (p.1 _ (Nat.lt_succ_self _)) p.2.1 lo g.1 g.next.1 g.2.1)

def Zeroed (T : Sheet) (h r : Nat) := ∀ j, j < h → T j r = num 0

theorem rebaseCoord (p : support E T (h+1) r x) (z : Zeroed T h r) :
    Coord (h+1) (view E T) (view E (move T h r s)) r x := by
  constructor
  · intro j l
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with e|e
    · have b := isNum (p.next.1 j l)
      exact ⟨0,level (T j x),z _ e,by simpa [view] using b,
        by simpa [view,move,Nat.ne_of_lt e] using b⟩
    subst j
    have a := onOrdinary (s:=s) p.2.1 (p.1 h l)
    have u := a.2.1
    refine ⟨level (T h r),level (T h x)-level (T h r),isNum (p.1 _ l),?_,a.2.2⟩
    rw [Nat.add_sub_of_le u];exact a.1
  intro j l
  simp [view,move,show j ≠ h by omega]

theorem raiseRel (orig : plain T) (b : stocked T s) (q : blank T E.m)
    (z : Zeroed T h r) (p : support E T (h+1) r r) :
    Rel E.m (h+1) s (tree E T) (tree E (move T h r s)) r := by
  refine ⟨onTree.mpr p,?_,?_⟩
  · intro a ok x u
    have safe : ∀ ⦃v j⦄, a v j → h < j := fun _ _ t => (ok t).2
    have g : support E (unveil T a) (h+1) r x := by rw [fixedSupport safe];exact onTree.mp u
    have y : Zeroed (unveil T a) h r := by
      intro j l;rw [unveilLow safe (by omega : j < h+1),z j l]
    simp only [tree,unveiledMove safe];exact rebaseCoord g y
  intro a ok x u k l h'
  have safe : ∀ ⦃v j⦄, a v j → h < j := fun _ _ t => (ok t).2
  have g : support E (unveil T a) (h+1) r x := by rw [fixedSupport safe];exact onTree.mp u
  simp only [tree,unveiledMove safe]
  exact atMark g (unveilPlain orig) (unveilStock b) q.unveilBlank l h'

theorem promote (orig : plain T) (b : stocked T s) (q : blank T E.m)
    (z : Zeroed T h r) (p : support E T (h+1) r r) (ab : a ≤ s) (sb : s ≤ v) :
    Fits E.m (h+1) s (env E T a) (env E (move T h r s) v) r :=
  ⟨ab,sb,fun _ _ => rfl,raiseRel orig b q z p⟩

#print axioms promote

theorem Remap.supportEq (u : Remap T U h i r s w) (a : zone T i w x) (l : i ≤ k) :
    support E T k x = support E U k x := by
  funext y;apply propext
  unfold support
  rw [regularSame (fun j _ => u.inside j x a),u.keep l a]

theorem siteOn : On (untag (tree E T) (spot w i)) w i x ↔ support E T i w x := by
  unfold On
  rw [untagEmpty]
  change support E (unveil T (spot w i)) i w x ↔ _
  rw [fixedSupport (i:=i) (by intro v j e;exact Nat.le_of_eq e.2)]

theorem siteZone (le : i ≤ h) :
    On (untag (tree E T) (spot w i)) w i =
      On (untag (tree E (move T h r s)) (spot w i)) w i := by
  funext x;apply propext
  rw [siteOn,siteOn]
  unfold support
  rw [moveKept le,regularSame (U:=move T h r s) (T:=T) (by
    intro j l;simp [move,show j ≠ h by omega])]

theorem afterSpot (lt : r < w) (le : i ≤ h)
    (low : keys T i w ≤ keys T i r)
    (ok : Allows (On (untag (tree E T) (spot w i)) w i) i mask)
    (p : On (untag (tree E T) (spot w i)) w i x) :
    Remap (unveil T (join (spot w i) mask))
      (unveil (move T h r s) (join (spot w i) mask)) h i r s w ∧
    zone (unveil T (join (spot w i) mask)) i w x ∧
    regular (unveil T (join (spot w i) mask)) i w ∧
    (regular T i r → regular (unveil T (join (spot w i) mask)) i r) := by
  have a : Allows (zone T i w) i (join (spot w i) mask) := by
    intro u j e
    rcases e with c|c
    · rcases c with ⟨rfl,rfl⟩;exact ⟨memLast _ _ _,Nat.le_refl _⟩
    exact ⟨(siteOn.mp (ok c).1).2.1,(ok c).2⟩
  have v : ∀ ⦃x j⦄, join (spot w i) mask x j → i ≤ j := fun _ _ g => (a g).2
  have e (u) : regular (unveil T (join (spot w i) mask)) i u ↔ regular T i u :=
    regularSame (fun _ l => unveilLow v l)
  refine ⟨remapExit lt le low a (.inl ⟨rfl,rfl⟩),?_,(e _).mpr (siteOn.mp p).1,(e _).mpr⟩
  unfold zone
  rw [unveilPath v (Nat.le_refl _)];exact (siteOn.mp p).2.1

theorem stableSite (orig : plain T) (b : stocked T s) (q : blank T E.m)
    (baseR : regular T i r) (lt : r < w) (le : i ≤ h) (hi : h < E.m)
    (low : keys T i w ≤ keys T i r) :
    Unchanged E.m i (untag (tree E T) (spot w i))
      (untag (tree E (move T h r s)) (spot w i)) w := by
  refine ⟨siteZone le,?_,?_,?_,?_⟩
  · intro a ok x p
    obtain ⟨u,d,_⟩ := afterSpot (s:=s) lt le low ok p
    funext j;exact (u.inside j x d).symm
  · intro a ok x p k l _
    obtain ⟨u,d,_⟩ := afterSpot (s:=s) lt le low ok p
    exact u.supportEq d l
  · intro a ok x p k l _ _
    obtain ⟨u,d,f,g⟩ := afterSpot (s:=s) lt le low ok p
    exact (u.short (unveilStock b) d l (regularOf f d) (g baseR) (by omega : 0 < E.m) _).symm
  intro a ok x p k l km y t
  obtain ⟨u,d,_⟩ := afterSpot (s:=s) lt le low ok p
  change support E (unveil T (join (spot w i) a)) k x y at t
  exact ExactSame (by omega) km q.unveilBlank (q.moveBlank hi).unveilBlank
    (u.sign (unveilPlain orig) (unveilStock b) d l t.1 t.next.1 t.2.1)

#print axioms stableSite

theorem pullSite {good : Context Nat → Nat → Prop} {B : Context Nat}
    (orig : plain T) (stock : stocked T s) (q : blank T E.m)
    (baseR : regular T i r) (lt : r < w) (le : i ≤ h) (hi : h < E.m)
    (low : keys T i w ≤ keys T i r) (ab : a ≤ b)
    (im : Image E.m i good (remove (env E (move T h r s) b) w i) w B) :
    Image E.m i good (remove (env E T a) w i) w B :=
  Image.pull (B:=remove (env E (move T h r s) b) w i) ab (fun _ _ => rfl)
    (stableSite orig stock q baseR lt le hi low) im

theorem removeNum (e : T i w = num p) : remove (env E T a) w i = env E T a := by
  have m : unveil T (spot w i) = T := by
    funext j z
    by_cases q : spot w i z j
    · rcases q with ⟨rfl,rfl⟩;simp [unveil,e,expose]
    simp [unveil,q]
  have same : untag (tree E T) (spot w i) = tree E T := by
    funext q;simp only [untag,tree,unveilJoin,m]
  unfold remove env
  simp only [same]

theorem newSite {good : Context Nat → Nat → Prop} {B : Context Nat}
    (orig : plain T) (stock : stocked T s) (q : blank T E.m)
    (baseR : regular T (h+1) r) (lt : r < w) (hi : h < E.m)
    (fresh : T h w = num p) (low : p ≤ level (T h r)) (ab : a ≤ b)
    (im : Image E.m h good (remove (env E (move T h r s) b) w h) w B) :
    Image E.m h good (env E T a) w B := by
  have keyLe : keys T h w ≤ keys T h r := by
    unfold keys
    rw [fresh]
    conv => rhs;rw [isNum (baseR h (by omega))]
    simpa [key] using low
  have g := pullSite orig stock q (fun j l => baseR j (by omega : j < h+1))
    lt (Nat.le_refl h) hi keyLe ab im
  rwa [removeNum fresh] at g

#print axioms pullSite
#print axioms newSite

end IHMS2.Marked
