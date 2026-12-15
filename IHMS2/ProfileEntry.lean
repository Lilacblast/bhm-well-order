import IHMS2.TightRaise

namespace IHMS2.Copies
open Columns

variable {M : Rows} {x y z r s h i j p k w : Nat} {b : Nat → Nat}

theorem colTri (x y : Col) : ColLT x y ∨ x = y ∨ ColLT y x := by
  by_cases e : ∀ j, x j = y j
  · exact Or.inr (Or.inl (funext e))
  obtain ⟨j,pre,u⟩ := colSplit (M:=fun j _ => x j) (N:=fun j _ => y j) (i:=0) e
  rcases u with a|a
  · exact Or.inl ⟨_,pre,a⟩
  exact Or.inr (Or.inr ⟨_,fun _ l => (pre _ l).symm,a⟩)

theorem colTrans {x y z : Col} (l : ColLT x y) (r : ColLT y z) : ColLT x z := by
  obtain ⟨i,a,u⟩ := l
  obtain ⟨j,b,v⟩ := r
  refine ⟨min i j,fun k t => (a k (by omega)).trans (b k (by omega)),?_⟩
  rcases Nat.lt_trichotomy i j with g|g|g
  · rw [Nat.min_eq_left (Nat.le_of_lt g),← b i g]; exact u
  · subst j; rw [Nat.min_self]; exact Nat.lt_trans u v
  rw [Nat.min_eq_right (Nat.le_of_lt g),a j g]; exact v

theorem matTri (X Y : Matrix) : MatLT X Y ∨ X = Y ∨ MatLT Y X := by
  induction X generalizing Y with
  | nil =>
    cases Y with
    | nil => exact .inr (.inl rfl)
    | cons => exact .inl .shorter
  | cons x xs ih =>
    cases Y with
    | nil => exact .inr (.inr .shorter)
    | cons y ys =>
      rcases colTri x y with a|a|a
      · exact .inl (.first a)
      · subst y
        rcases ih ys with m|m|m
        · exact .inl (.rest m)
        · rw [m]; exact .inr (.inl rfl)
        exact .inr (.inr (.rest m))
      exact .inr (.inr (.first a))

theorem matTrans {X Y Z : Matrix} (l : MatLT X Y) (r : MatLT Y Z) : MatLT X Z := by
  induction l generalizing Z with
  | shorter => cases r <;> exact .shorter
  | first a =>
    cases r with
    | first b => exact .first (colTrans a b)
    | rest => exact .first a
  | rest _ ih =>
    cases r with
    | first b => exact .first b
    | rest b => exact .rest (ih b)

theorem coneTogether (M : Rows) (h : Nat) (b : Nat → Nat) (x y z : Nat) :
    ∃ f : Nat → Matrix,
      ∀ i ∈ [x,y,z], ∀ j ∈ [x,y,z], (ConeLT M h b i j ↔ MatLT (f i) (f j)) ∧
        (f i).length = b i := by
  let a := fun j => max (M j x) (max (M j y) (M j z))
  have common (i) (m : i ∈ [x,y,z]) : Common a h (drop M i) := by
    intro j _
    simp [drop,a]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl <;> omega
  refine ⟨fun i => cols (raised h a (drop M i)) 0 (b i),fun i im j jm => ⟨?_,?_⟩⟩
  · rw [ConeLT,localDict,commonBase (common _ im) (common _ jm)]
  simp [cols]

theorem coneBetween (q : ConeLT M h b x z) (y : Nat) :
    ConeLT M h b x y ∨ ConeLT M h b y z := by
  obtain ⟨f,e⟩ := coneTogether M h b x y z
  rw [(e x (by simp) z (by simp)).1] at q
  rw [(e x (by simp) y (by simp)).1,(e y (by simp) z (by simp)).1]
  rcases matTri (f y) (f x) with a|a|a
  · exact .inr (matTrans a q)
  · rw [a];exact .inr q
  exact .inl a

theorem coneAsym (q : ConeLT M h b x y) (v : ConeLT M h b y x) : False := by
  obtain ⟨f,e⟩ := coneTogether M h b x y x
  exact matAsym ((e _ (by simp) _ (by simp)).1.mp q) ((e _ (by simp) _ (by simp)).1.mp v)

theorem coneBridge (d : Match M j x p) (l : j ≤ h) (g : Mountain M p) :
    ConeLT M h b x p ↔ ConeLT M j b x p := by
  apply localBridge l
  intro k u _
  simp only [drop,Nat.add_zero]
  rcases Nat.lt_or_eq_of_le u with a|a
  · exact d.tail k a
  subst k; exact d.chain.rank (g.canon j)

#print axioms coneBetween

def FirstAt (M : Rows) (h x : Nat) :=
  ∀ y, Match M h y x → y < x → False

theorem firstAtOrBefore (M : Rows) (h x : Nat) :
    ∃ v, Match M h v x ∧ FirstAt M h v := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases e : FirstAt M h x
    · exact ⟨x,Match.self M h x,e⟩
    apply Classical.byContradiction
    intro no
    apply e
    intro y m l
    obtain ⟨v,d,f⟩ := ih y l
    exact no ⟨v,d.join m,f⟩

theorem lastMatch (m : Match M h x p) (l : x < p) : ∃ s, Nearest M h s p := by
  generalize g : p-x = d
  induction d using Nat.strongRecOn generalizing x with
  | ind d ih =>
    by_cases a : ∀ y, Match M h y p → y < p → y ≤ x
    · exact ⟨x,m,l,a⟩
    apply Classical.byContradiction
    intro no
    apply a
    intro y n b
    exact Nat.le_of_not_gt (fun u => no (ih (p-y) (by omega) n b rfl))

def FirstBound (M : Rows) (w : Nat) (b : Nat → Nat) (h : Nat) :=
  ∀ p, p < w → ∀ x, Match M h x p → FirstAt M h x → ¬ ConeLT M h b x p

def SortedSame (M : Rows) (w : Nat) (b : Nat → Nat) :=
  ∀ p, p < w → ∀ x, Match M 0 x p → ¬ ConeLT M 0 b x p

structure Source (M : Rows) (w : Nat) (b : Nat → Nat) : Prop where
  sizes : Lengths M w b
  mountain : ∀ p, p < w → Mountain M p
  ordered : SortedSame M w b
  tests : Testimony M w

theorem blockerTransfer (data : Source M w b) (fit : p < w) (u : Nearest M h s p)
    (lower : ∀ j, j < h → FirstBound M w b j)
    (illegal : ¬ Mountain (tight M h p) p) :
    ∃ v, v < p ∧ Nearest M h s v ∧ ¬ ConeLT M h b v p := by
  have g := data.mountain p fit
  obtain ⟨j,x,obs⟩ := lowObstacle g u illegal
  have d := obs.profile g u
  obtain ⟨v,m,first⟩ := firstAtOrBefore M j x
  have a := m.join d
  have l := Nat.lt_of_le_of_lt (pathLimit m.chain.1) obs.early
  exact ⟨v,l,sameNearest a obs.low u,fun q => lower j obs.low p fit v a first
    ((coneBridge a (Nat.le_of_lt obs.low) g).mp q)⟩

theorem firstBound (data : Source M w b) (h : Nat) : FirstBound M w b h := by
  induction h using Nat.strongRecOn with
  | ind h lower =>
    intro p
    induction p using Nat.strongRecOn with
    | ind p earlier =>
      intro fit x m first crossing
      have pos : 0 < h := by
        by_cases z : h = 0
        · subst h; exact False.elim (data.ordered _ fit _ m crossing)
        omega
      have lt : x < p := by
        rcases Nat.lt_or_eq_of_le (pathLimit m.chain.1) with l|l
        · exact l
        subst x; exact False.elim (coneAsym crossing crossing)
      obtain ⟨s,u⟩ := lastMatch m lt
      have contradict (z) (matchZ : Match M h z p) (l : z < p)
          (bound : ¬ ConeLT M h b z p) : False := by
        have lo : x ≤ z := Nat.le_of_not_gt (fun g =>
          first _ (matchZ.narrow m (Nat.le_of_lt g)) g)
        exact earlier z l (Nat.lt_trans l fit) _ (m.narrow matchZ lo) first
          ((coneBetween crossing z).resolve_right bound)
      by_cases legal : Mountain (tight M h p) p
      · obtain ⟨z,a,l,c,_⟩ := raisedWitness data.sizes data.tests fit pos (data.mountain _ fit) u legal
        exact contradict z a l (fun q => coneAsym c q)
      obtain ⟨v,l,n,big⟩ := blockerTransfer data fit u lower legal
      have xs : x ≤ s := u.2.2 x m lt
      exact earlier v l (Nat.lt_trans l fit) _ ((m.narrow u.1 xs).join n.1) first
        ((coneBetween crossing v).resolve_right big)

#print axioms blockerTransfer
#print axioms firstBound

theorem fullUnderCap (d : s < p) (size : p-s < b s) :
    Block M (tight M h p) h p s b s := by
  rw [Block,localDict]
  have a := unchanged M h p
  have bpre := oldPrefix a.pre s
  refine .inr ⟨p-s,h,size,Nat.lt_succ_self _,⟨?_,?_⟩,?_⟩
  · exact fun i l j => (sameSlice bpre l j).symm
  · intro j l
    have eq : Live (drop (tight M h p) s) j (p-s) ↔ Live (drop M s) j (p-s) := by
      rw [← inDrop (Nat.le_of_lt d),← inDrop (Nat.le_of_lt d),keepPath (.inr l)]
    have endEq : drop (tight M h p) s j (p-s) = drop M s j (p-s) := by
      unfold drop; rw [Nat.add_sub_of_le (Nat.le_of_lt d)]; exact a.below j l
    simp only [fixed,eq,endEq,bpre 0 (by omega)]
  · simp [fixed,drop,Nat.add_sub_of_le (Nat.le_of_lt d),tight,Field.lt]

theorem belowCap (d : s < p) (size : p-s < b s) (bound : ¬ ConeLT M h b s r) :
    Block M (tight M h p) h p s b r := by
  let a := shared (drop M s) (drop M r)
  have cs : Common a h (drop M s) := fun _ _ => Nat.le_max_left _ _
  have cr : Common a h (drop M r) := fun _ _ => Nat.le_max_right _ _
  have cy : Common a h (drop (tight M h p) s) := by
    intro j l
    simpa [drop,tight,Nat.ne_of_lt d] using cs j l
  have pre := fullUnderCap (M:=M) (h:=h) d size
  rw [Block,localDict,← commonBase cs cy] at pre
  rw [ConeLT,localDict,← commonBase cs cr] at bound
  rw [Block,localDict,← commonBase cr cy]
  rcases (matTri _ _).resolve_left bound with eq|l
  · rw [← eq]; exact pre
  exact matTrans l pre

theorem priorLong (data : Source M w b) (pw : p < w) (ph : 0 < h)
    (v : Match M h s p) (l : s < p) : p-s < b s :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (data.sizes.bound p pw).1)
    (data.sizes.nested pw ph (candidateOfPath v.chain.1 l))

#print axioms belowCap

theorem strictReturn (data : Source M w b) (ph : 0 < h)
    (pw : p < w) (u : Nearest M h s p) :
    ∃ z, Match M h z p ∧ z < p ∧ ConeLT M h b p z ∧
      ∀ r, Match M h r p → r < s → ¬ ConeLT M h b s r → r < z := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases g : Mountain (tight M h p) p
    · obtain ⟨z,d,l,q,blk⟩ := raisedWitness data.sizes data.tests pw ph
        (data.mountain _ pw) u g
      exact ⟨z,d,l,q,fun r m fit le => blk r m fit
        (belowCap u.2.1 (priorLong data pw ph u.1 u.2.1) le)⟩
    obtain ⟨v,l,n,big⟩ := blockerTransfer data pw u (fun j _ => firstBound data j) g
    obtain ⟨z,d,a,q,blk⟩ := ih v l (Nat.lt_trans l pw) n
    have zs := n.2.2 z d a
    have m := (d.narrow n.1 zs).join u.1
    refine ⟨z,m,Nat.lt_trans a l,(coneBetween q p).resolve_left big,?_⟩
    intro r e lt le
    exact blk r ((e.narrow u.1 (Nat.le_of_lt lt)).join n.1) lt le

theorem fullRange (data : Source M w b) (ph : 0 < h) (pw : p < w)
    (step : Nearest M h r x) (next : Match M h x p) (l : x < p)
    (floor : ∀ y, Match M h y p → x ≤ y → y < p → ¬ ConeLT M h b y r) :
    ConeLT M h b p x := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    obtain ⟨s,u⟩ := lastMatch next l
    obtain ⟨z,m,lt,c,above⟩ := strictReturn data ph pw u
    have xs := u.2.2 _ next l
    have rz := above r (step.1.join next) (Nat.lt_of_lt_of_le step.2.1 xs)
      (floor s u.1 xs u.2.1)
    rcases Nat.lt_trichotomy z x with a|a|a
    · exact False.elim (Nat.not_le_of_lt rz (step.2.2 _ (m.narrow next (Nat.le_of_lt a)) a))
    · rw [← a]; exact c
    have d := ih z lt (Nat.lt_trans lt pw) (next.narrow m (Nat.le_of_lt a)) a
      (fun y f v t => floor _ (f.join m) v (Nat.lt_trans t lt))
    exact (coneBetween c x).resolve_right (fun e => coneAsym d e)

#print axioms strictReturn
#print axioms fullRange

end IHMS2.Copies
