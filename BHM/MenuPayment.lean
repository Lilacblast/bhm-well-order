import BHM.PositiveForm

namespace IHMS2.Marked
open Copies Spine Field Letter Link

/-- A finite use of a registry. The predicate for images at row i
is determined before assigning a new stamp at that row. -/
structure Registry where
  admissible : Nat → Context Nat → Nat → Prop
  menu : Nat → Nat → Context Nat → Nat → Prop

variable {E : Layout} {T U : Sheet} {x y z r s h i j v k w t n m a b p d : Nat}
  {D : Registry}

def Due (D : Registry) (E : Layout) (T : Sheet) (a i r : Nat) :=
  ∀ ⦃w c p⦄, r < w → w < E.n → gate (keys T) i r w → T i w = tag c p →
  ∀ B, Image E.m i (D.admissible i) (remove (env E T a) w i) w B → D.menu i c B w

def FreshDue (D : Registry) (E : Layout) (T : Sheet) (a i r s : Nat) :=
  ∀ ⦃w p⦄, r < w → w < E.n → gate (keys T) i r w → T i w = num p → p ≤ level (T i r) →
  ∀ B, Image E.m i (D.admissible i) (env E T a) w B → D.menu i s B w

theorem lowerDue (q : Due D E T a i r) (lo : i < h) (hi : h < E.m)
    (orig : plain T) (stock : stocked T s) (pad : blank T E.m)
    (base : regular T i r) (ab : a ≤ b) :
    Due D E (move T h r s) b i r := by
  intro w c p l f g e B m
  have u : T i w = tag c p := by simpa [move,Nat.ne_of_lt lo] using e
  apply q l f ((gateBelow lo).mp g) u B
  have d : keys T i w ≤ keys T i r := by simp [keys,u,key]
  exact pullSite orig stock pad base l (Nat.le_of_lt lo) hi d ab m

theorem currentDue (q : Due D E T a h r) (fresh : FreshDue D E T a h r s)
    (hi : h < E.m) (orig : plain T) (stock : stocked T s) (pad : blank T E.m)
    (base : regular T (h+1) r) (ab : a ≤ b) :
    Due D E (move T h r s) b h r := by
  intro w c p l f g e B m
  have gate := (gateAtRoot (base _ (by omega))).mp g
  simp only [move,if_pos rfl,if_neg (Nat.ne_of_gt l),if_pos gate] at e
  cases u : T h w with
  | tag z d =>
    have v : T h w = tag c p := by simp [← e,u,shift]
    have d : keys T h w ≤ keys T h r := by simp [keys,v,key]
    exact q l f gate v B (pullSite orig stock pad (fun j m => base j (by omega : j<h+1))
      l (Nat.le_refl h) hi d ab m)
  | num n =>
    by_cases v : n ≤ level (T h r)
    · simp [u,shift,v] at e
      obtain ⟨rfl,rfl⟩ := e
      exact fresh l f gate u v B (newSite orig stock pad base l hi u v ab m)
    simp [u,shift,v] at e
  | star z => simp [u,shift] at e

theorem gateRel (f : Rel E.m h s (tree E T) (tree E U) r)
    (le : h ≤ E.m) (pw : w < E.n) :
    gate (keys U) h r w ↔ gate (keys T) h r w := by
  have a := onTree.mp f.root
  have sup : support E T h r = support E U h r := (relLevel f le a).supp
  have left : regular U h r := (show support E U h r r from sup ▸ a).1
  have member (v) (d : v < E.n) :
      r ∈ path (keys U) h v ↔ r ∈ path (keys T) h v :=
    ⟨fun u => (show support E T h r v from sup ▸ (show support E U h r v from ⟨left,u,d⟩)).2.1,
     fun u => (show support E U h r v from sup ▸ (show support E T h r v from ⟨a.1,u,d⟩)).2.1⟩
  have c := relCarry f le
  unfold gate;rw [member w pw];apply and_congr_right
  intro on
  have g : support E T h r w := ⟨a.1,on,pw⟩
  have p (v) (m : segment (keys T) h r w v) : keys U h v = keys T h v :=
    congrArg key (relEqual f (c.inside a g m) h (Nat.le_refl _))
  have stem : keys U h r = keys T h r := congrArg key (relEqual f a h (Nat.le_refl _))
  constructor
  · intro e v m t l
    have d : segment (keys T) h r w v := ⟨m,Nat.le_of_lt t⟩
    rw [← stem,← p v d];exact e _ ((c.segmentEq a g _).mpr d).1 t l
  intro e v m t l
  have d := (c.segmentEq a g _).mp ⟨m,Nat.le_of_lt t⟩
  rw [stem,p v d];exact e _ d.1 t l

#print axioms currentDue
#print axioms gateRel

theorem inheritDue (f : Fits E.m h s (env E T a) (env E U b) x)
    (le : h ≤ E.m) (u : support E T (h+1) r x) (old : Due D E T a h r) :
    Due D E U b h x := by
  intro w c p l g t e B im
  have d : Rel E.m h s (tree E T) (tree E U) x := f.2.2.2
  have test := (gateRel d le g).mp t
  have m : support E T h x w := ⟨(u.lower (Nat.le_succ _)).next.1,test.1,g⟩
  have parent := gateOfGate u.2.1 test l
  have val := (relEqual d m _ (Nat.le_refl _)).symm.trans e
  apply old (Nat.lt_of_le_of_lt (pathLimit u.2.1) l) g parent val B
  exact Image.viaExit f (onTree.mpr m) im (nestedTree _ _) (nestedUntag _ _ _) le

theorem inheritLaw (f : Fits E.m h s (env E T a) (env E U b) x)
    (le : h < E.m) (u : support E T (h+1) r x)
    (old : Law E T h (support E T (h+1) r)) :
    Law E U h (support E U (h+1) x) := by
  have d : Rel E.m h s (tree E T) (tree E U) x := f.2.2.2
  have e : support E T (h+1) x = support E U (h+1) x := by
    have q := d.tests empty (noneAllowed _ _) x d.root _ (Nat.le_succ h) le
    simpa only [tree,zeroMask,view] using q.supp
  rw [← e]
  have c := relCarry d (Nat.le_of_lt le)
  have sub (y) (b : support E T (h+1) x y) : support E T h x y := b.lower (Nat.le_succ _)
  obtain ⟨k,g⟩ := c.height
  have small : Carry E T U h (support E T (h+1) x) :=
    ⟨closedSupport _ _ _ _, fun _ _ a b => c.segmentEq (sub _ a) (sub _ b),
      ⟨k,fun y b => g _ (sub y b)⟩,fun _ _ a b => c.tails (sub _ a) (sub _ b),
      fun _ _ a b => c.signs (sub _ a) (sub _ b)⟩
  exact small.transmit (old.small fun y m => ⟨u.1,transit u.2.1 m.2.1,m.2.2⟩)

/-- Physical sibling sorting below the root. -/
def Siblings (E : Layout) (T : Sheet) (r : Nat) :=
  ∀ ⦃x y⦄, support E T 1 r x → support E T 1 r y → x < y →
  past (keys T) 1 x = past (keys T) 1 y → ¬ Lex (body E T x) (body E T y)

theorem belowRoot (a : support E T 1 r x) (b : support E T 1 r y)
    (l : x < y) (e : past (keys T) 1 x = past (keys T) 1 y) : r < x := by
  rcases Nat.lt_or_eq_of_le (pathLimit a.2.1) with d|d
  · exact d
  subst x
  have m := pastMem.mpr ⟨b.2.1,l⟩
  rw [← e] at m;exact (pastMem.mp m).2

theorem lowerSiblings (orig : plain T) (b : stocked T s) (q : blank T E.m)
    (ph : 0 < h) (hi : h < E.m) (p : regular T (h+1) r) (e : Siblings E T r) :
    Siblings E (move T h r s) r := by
  intro x y a f l eq
  rw [supportKept (k:=0) p (by omega)] at a f
  unfold past at eq
  rw [moveKept ph,moveKept ph] at eq
  have sign := lowerSign orig b (k:=0) (x:=x) (y:=y) (fun _ d => False.elim (by omega))
    (fun _ d => False.elim (by omega)) (by simp [path];omega) eq (belowRoot a f l eq) ph
  have left := ExactSame (by omega) (by omega) q (q.moveBlank hi) sign
  exact mt left.1.mpr (e a f l eq)

#print axioms inheritDue
#print axioms inheritLaw
#print axioms lowerSiblings

variable {R : Rows}

theorem edgeFromPast (a : past R k y = path R k v) :
    Edge R k v y := by
  have e := pastMem.mp (show v ∈ past R k y from a.symm ▸ memLast _ _ _)
  refine ⟨e.1,e.2,?_⟩
  intro z u g
  have m := pastMem.mpr ⟨u.1,g⟩
  rw [a] at m;exact Nat.le_antisymm (pathLimit m) u.2

theorem edgeBack (d : support E T 1 r v)
    (e : Edge (keys (move T 0 r s)) 1 v x) :
    Edge (keys T) 1 v x := by
  have p := d.1 0 (by omega)
  have on := (keepActive d.2.1 p).mp e.1
  refine ⟨on,e.2.1,?_⟩
  intro u m hi
  have q := comparable (transit d.2.1 on) m.1 (Nat.le_trans (pathLimit d.2.1) m.2)
  exact e.2.2 u ⟨(keepActive (s:=s) q p).mpr m.1,m.2⟩ hi

theorem startSiblings (orig : plain T) (b : stocked T s) (q : blank T E.m)
    (hi : 0 < E.m) (p : regular T 1 r) (e : Siblings E T r) :
    Siblings E (move T 0 r s) r := by
  intro x y a f l eq
  have lo := belowRoot a f l eq
  have src := pastMem.mpr ⟨a.2.1,lo⟩
  have same : past (keys T) 1 x = past (keys T) 1 y := by
    cases h : dad (keys (move T 0 r s)) 0 x with
    | none =>
      have empty := List.getLast?_eq_none_iff.mp
        (show (past (keys (move T 0 r s)) 1 x).getLast? = none from h)
      rw [empty] at src;contradiction
    | some v =>
      have hx := atDad h
      have hy := eq.symm.trans hx
      rw [hx] at src
      have z := edgeFromPast hx
      have d : support E (move T 0 r s) 1 r v := ⟨a.1,src,Nat.lt_trans z.2.1 a.2.2⟩
      rw [supportKept (k:=0) p (Nat.le_refl _)] at d
      exact (edgeBack d z).pastEq.trans (edgeBack d (edgeFromPast hy)).pastEq.symm
  rw [supportKept (k:=0) p (Nat.le_refl _)] at a f
  have sign := centerSign orig b (h:=0) (x:=x) (y:=y) (fun _ d => False.elim (by omega))
    (fun _ d => False.elim (by omega)) a.2.1 f.2.1 (by simp [path];omega) lo
  have left := ExactSame hi (Nat.zero_le _) q (q.moveBlank hi) sign
  exact mt left.1.mpr (e a f l same)

#print axioms startSiblings

end IHMS2.Marked
