import IHMS2.ExitAlignment

namespace IHMS2.Marked
open Copies Spine Field Letter

variable {R : Rows} {T : Sheet} {x y z r s h i j p k w t : Nat}
variable {pre l : List Nat}

/-- A common initial segment followed by matched relative positions.
Unlike Outside the suffix may start at the local root. -/
def Paired (R : Rows) (j x y t : Nat) :=
  ∃ pre l, (∀ u ∈ pre, u < x) ∧
    path R j (x+t) = pre ++ lift x l ∧ path R j (y+t) = pre ++ lift y l

theorem Outside.pair (u : Outside R j x y t) : Paired R j x y t := by
  obtain ⟨p,l,lo,_,a,b⟩ := u
  exact ⟨p,l,lo,a,b⟩

theorem Paired.next (a : Paired R j x y t)
    (eq : ∀ i, i ≤ t → R j (x+i) = R j (y+i)) :
    Paired R (j+1) x y t := by
  obtain ⟨p,l,b,u,v⟩ := a
  have e (i) (m : i ∈ l) : R j (x+i) = R j (y+i) := by
    have g : x+i ∈ path R j (x+t) := u.symm ▸ List.mem_append_right _ (liftMem m _)
    have := pathLimit g
    exact eq _ (by omega)
  obtain ⟨p',l',f,_,m,n⟩ := trimTogether (R j) p e
  exact ⟨p',l',fun _ g => b _ (f.subset g),by rw [path,u,m],by rw [path,v,n]⟩

theorem stack (f : Nat → Nat) (u v : List Nat) :
    records f (u ++ v) = records f (records f u ++ v) := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    by_cases h : Above f (f x) u
    · have k : Above f (f x) (records f u) := fun y m => h _ (mem_of_records m)
      rw [List.cons_append,records,records,if_pos h,List.cons_append,records]
      simp only [above_append,h,k,ih,true_and]
    rw [List.cons_append,records,if_neg (fun g => h (above_append.mp g).1),
      records,if_neg h,ih]

theorem Local.stack (a : Local R j x t l) :
    records (R j) (path R j (x+t)) =
      records (R j) (path R (j+1) x ++ lift x l) := by
  unfold Local at a
  rw [a,Marked.stack (R j) (path R j x)]
  rfl

theorem Internal.pair (a : Internal R j x y t)
    (same : past R (j+1) x = past R (j+1) y)
    (eq : ∀ i, i ≤ t → R j (x+i) = R j (y+i)) :
    Paired R (j+1) x y t := by
  obtain ⟨l,u,v⟩ := a
  have e (i) (m : i ∈ 0::l) : R j (x+i) = R j (y+i) := by
    rcases List.mem_cons.mp m with rfl|n
    · exact eq _ (Nat.zero_le _)
    exact eq _ (u.info n).2
  obtain ⟨p',l',f,_,m,n⟩ := trimTogether (R j) (past R (j+1) x) e
  refine ⟨p',l',fun _ q => (pastMem.mp (f.subset q)).2,?_,?_⟩
  · rw [path,u.stack,pathEnd R (j+1) x,List.append_assoc]
    exact m
  rw [path,v.stack,pathEnd R (j+1) y,List.append_assoc,← same]
  exact n

#print axioms Internal.pair

theorem visibleGate (lx : x ≤ y)
    (a : ∀ u ∈ pre, u < x) (b : ∀ i ∈ l, r < x+i)
    (px : path R j (x+t) = pre ++ lift x l)
    (py : path R j (y+t) = pre ++ lift y l)
    (eq : ∀ i ∈ l, i < t → R j (x+i) = R j (y+i)) :
    gate R j r (x+t) ↔ gate R j r (y+t) := by
  have test (v) (lo : x ≤ v) (p : path R j (v+t) = pre ++ lift v l) :
      gate R j r (v+t) ↔
      r ∈ pre ∧ (∀ u ∈ pre, r < u → R j r < R j u) ∧
      ∀ i ∈ l, i < t → R j r < R j (v+i) := by
    have alt (i) (q : i ∈ l) : r < v+i := Nat.lt_of_lt_of_le (b _ q) (by omega)
    have absent : r ∉ lift v l := by
      intro m
      obtain ⟨i,h,g⟩ := List.mem_map.mp m
      exact Nat.ne_of_gt (alt i h) g
    unfold gate
    rw [p,List.mem_append,or_iff_left absent]
    constructor
    · rintro ⟨m,q⟩
      refine ⟨m,fun u d f => q u (List.mem_append_left _ d) f
        (Nat.lt_of_lt_of_le (a u d) (by omega)),?_⟩
      exact fun i d f => q _ (List.mem_append_right _ (liftMem d _)) (alt i d) (by omega)
    rintro ⟨m,g,d⟩
    refine ⟨m,?_⟩
    intro u e f h
    rcases List.mem_append.mp e with z|z
    · exact g _ z f
    obtain ⟨i,y,rfl⟩ := List.mem_map.mp z
    exact d i y (by omega)
  rw [test x (Nat.le_refl _) px,test y (by omega) py]
  exact and_congr_right (fun _ => and_congr_right (fun _ => forall_congr' fun i =>
    forall_congr' fun q => forall_congr' fun d => by rw [eq i q d]))

theorem Outside.sameGate (a : Outside (keys T) j x y t) (outer : r ≤ x)
    (le : x ≤ y) (eq : ∀ i, i < t → code T k x j i = code T k y j i) :
    gate (keys T) j r (x+t) ↔ gate (keys T) j r (y+t) := by
  obtain ⟨p,l,lo,pos,m,n⟩ := a
  apply visibleGate le lo (fun i h => by have := pos i h;omega) m n
  intro i h sm
  obtain ⟨_,a⟩ := unrooted lo pos m h
  obtain ⟨_,b⟩ := unrooted (fun _ z => Nat.lt_of_lt_of_le (lo _ z) le) pos n h
  have e := eq i sm
  rw [outsideRaw a (pos i h),outsideRaw b (pos i h)] at e
  exact congrArg key e

theorem Paired.sameGate (a : Paired R j x y t) (outer : r < x)
    (le : x ≤ y) (eq : ∀ i, i < t → R j (x+i) = R j (y+i)) :
    gate R j r (x+t) ↔ gate R j r (y+t) := by
  obtain ⟨p,l,lo,m,n⟩ := a
  exact visibleGate le lo
    (fun _ _ => by omega) m n (fun i _ g => eq i g)

theorem afterLocal (orig : plain T) (ax : regular T k x) (ay : regular T k y)
    (rel : x ∈ path (keys T) k y)
    (same : past (keys T) (k+1) x = past (keys T) (k+1) y)
    (gt : k < h) (e : ∀ j, j < h → EqualRow T k j x y t) :
    Paired (keys T) h x y t := by
  have high (j) (l : k ≤ j) (m : j < h) (i) (u : i ≤ t) :
      keys T j (x+i) = keys T j (y+i) := by
    have eq := e j m i u
    simp only [code,if_neg (Nat.not_lt_of_ge l)] at eq
    exact congrArg key eq
  induction h with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ gt) with g|g
    · exact (ih g (fun _ l => e _ (by omega)) (fun _ l m => high _ l (by omega))).next
        (high j (by omega) (by omega))
    subst j
    have u := align orig (Nat.le_refl k) ax ay rel (fun _ l => e _ (by omega))
    rcases u with a|a
    · exact a.pair same (high _ (Nat.le_refl _) (by omega))
    exact a.pair.next (high _ (Nat.le_refl _) (by omega))

#print axioms Outside.sameGate
#print axioms afterLocal

def stocked (T : Sheet) (s : Nat) := ∀ j i, old s (T j i)

open Classical in
noncomputable def move (T : Sheet) (h r s : Nat) : Sheet := fun j z =>
  if j = h then
    if z = r then num 0
    else if gate (keys T) h r z then shift s (level (T h r)) (T h z)
    else T h z
  else T j z

theorem moveKept (low : j ≤ h) (z : Nat) :
    path (keys (move T h r s)) j z = path (keys T) j z := by
  apply pathEq
  intro i l u _
  simp [keys,move,show i ≠ h by omega]

theorem moveLow (low : j < h) :
    code (move T h r s) k x j t = code T k x j t := by
  have eq : gate (keys (move T h r s)) j x (x+t) ↔ gate (keys T) j x (x+t) := by
    simp only [gate,moveKept (Nat.le_of_lt low)];simp [keys,move,Nat.ne_of_lt low]
  unfold code
  by_cases g : gate (keys T) j x (x+t)
  · simp [g,eq.mpr g,move,Nat.ne_of_lt low]
  simp [g,mt eq.mp g,move,Nat.ne_of_lt low]

theorem earlierRows (q : EarlierCode (code T k x) (code T k y) t h) :
    ∀ j, j < h → EqualRow T k j x y t := by
  intro j l i b
  rcases Nat.lt_or_eq_of_le b with u|u
  · exact q.1 _ u _
  subst i;exact q.2 _ l

theorem rawGE (a : k ≤ j) : code T k x j t = T j (x+t) := by
  simp [code,Nat.not_lt_of_ge a]

def Agrees (a b c d : Letter) := (a = b ↔ c = d) ∧ (lt a b ↔ lt c d)

theorem sameShift (a : plain T) (b : stocked T s) (ne : x ≠ r) (ny : y ≠ r)
    (q : gate (keys T) h r x ↔ gate (keys T) h r y) :
    Agrees (move T h r s h x) (move T h r s h y) (T h x) (T h y) := by
  unfold move
  by_cases d : gate (keys T) h r x
  · simp only [if_pos rfl,if_neg ne,if_neg ny,if_pos d,if_pos (q.mp d)]
    have l := shiftLt (a:=level (T h r)) (b h x) (b h y) (a h x) (a h y)
    have g := shiftLt (a:=level (T h r)) (b h y) (b h x) (a h y) (a h x)
    exact ⟨sameLetter l g,l⟩
  simp [Agrees,ne,ny,d,mt q.mpr d]

/-- Lower-level returns and complete P0 siblings. At k=0 only
the past in row 0 (physical row, path level 1) has to agree. -/
theorem lowerSign (a : plain T) (b : stocked T s)
    (ax : regular T k x) (ay : regular T k y) (rel : x ∈ path (keys T) k y)
    (same : past (keys T) (k+1) x = past (keys T) (k+1) y)
    (outer : r < x) (low : k < h) :
    Exact (code (move T h r s) k x) (code (move T h r s) k y) (code T k x) (code T k y) := by
  intro t j q
  rcases Nat.lt_trichotomy j h with l|e|g
  · simp [moveLow l]
  · subst j
    have le := pathLimit rel
    have u := afterLocal a ax ay rel same low (earlierRows q)
    have d := u.sameGate outer le (by
      intro i l
      have eq := q.1 i l h
      rw [rawGE (Nat.le_of_lt low),rawGE (Nat.le_of_lt low)] at eq
      exact congrArg key eq)
    simp only [rawGE (Nat.le_of_lt low)]
    exact sameShift a b (by omega) (by omega) d
  have high := Nat.le_of_lt (Nat.lt_trans low g)
  simp [rawGE high,move,Nat.ne_of_gt g]

#print axioms lowerSign

end IHMS2.Marked
