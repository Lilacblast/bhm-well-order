import BHM.ArrayBasics

namespace BHM.Engine
open IHMS2 IHMS2.Columns IHMS2.Copies IHMS2.Spine
variable {M N : Rows} {L R : Matrix} {p n k i j b s r d t x y h u w m : Nat}

/-- The first physical row starts at the preceding column. Higher
rows start at the father from one row down. -/
def prev (M : Rows) : Nat → Nat → Option Nat
  | 0, 0 => none
  | 0, t+1 => some t
  | j+1, t => dad M j t

def walk (f : Nat → Option Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, x => x :: match f x with
    | none => []
    | some y => walk f k y

def ancestry (M : Rows) (j x : Nat) := walk (prev M j) (x+1) x

def parent (M : Rows) (j x : Nat) :=
  (ancestry M j x).tail.find? (fun t => decide (M j t < M j x))

theorem walkEq (M : Rows) (j) (l : x < k) :
    walk (prev M j) k x = (path M j x).reverse := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    rw [walk,pathEnd M j x,List.reverse_concat]
    cases j with
    | zero =>
      have p : past M 0 x = List.range x := by simp [past,path,List.range_succ]
      rw [p]
      cases x with
      | zero => rfl
      | succ x =>
        rw [prev]
        exact congrArg (List.cons (x+1)) (ih (x:=x) (by omega))
    | succ j =>
      rw [prev]
      cases e : dad M j x with
      | none => rw [nonePast.mp e];rfl
      | some y =>
        rw [atDad e]
        have := (dadPath e).2
        exact congrArg (List.cons x) (ih (x:=y) (by omega))

theorem ancestryEq (M : Rows) (j x) : ancestry M j x = (path M j x).reverse :=
  walkEq M j (Nat.lt_succ_self _)

theorem ancestryMem : r ∈ ancestry M j x ↔ r ∈ path M j x := by
  rw [ancestryEq,List.mem_reverse]

theorem pastWalk (M : Rows) (j x) : (ancestry M j x).tail = (past M j x).reverse := by
  rw [ancestryEq,List.tail_reverse];rfl

theorem searchEq (f : Nat → Nat) (xs : List Nat) (x : Nat) :
    xs.reverse.find? (fun t => decide (f t < f x)) =
      (records f (xs ++ [x])).dropLast.getLast? := by
  cases e : xs.reverse.find? (fun t => decide (f t < f x)) with
  | none =>
    have hi : WeakAbove f (f x) xs := by
      intro y m
      exact Nat.le_of_not_gt fun l => List.find?_eq_none.mp e _ (List.mem_reverse.mpr m)
        (decide_eq_true l)
    rw [noParent f _ _ hi];rfl
  | some y =>
    obtain ⟨low,a,b,eq,hi⟩ := List.find?_eq_some_iff_append.mp e
    have t : WeakAbove f (f x) a.reverse := by
      intro z m
      have d := hi _ (List.mem_reverse.mp m)
      simp at d;exact d
    rw [List.reverse_eq_iff.mp eq,List.reverse_append,List.reverse_cons,
      nearest _ _ _ _ _ (of_decide_eq_true low) t,List.dropLast_concat]
    have z := beforeEnd f b.reverse y
    rw [z,List.getLast?_concat]

theorem parentEq (M : Rows) (j x : Nat) : parent M j x = dad M j x := by
  rw [parent,pastWalk,searchEq,← pathEnd];rfl

theorem anEq (M : Rows) (r j x) :
    r ∈ walk (parent M j) (x+1) x ↔ r ∈ path M (j+1) x := by
  rw [show parent M j = prev M (j+1) by funext x;rw [parentEq,prev],walkEq _ _ (by omega),
    List.mem_reverse]

def pivot (M : Rows) (n p : Nat) :=
  (List.range n).reverse.find? (fun j => decide (0 < M j p))

theorem pivotNone (a : Fits M (p+1) n) :
    pivot M n p = none ↔ (fun j => M j p) = zero := by
  rw [pivot,List.find?_eq_none]
  constructor
  · intro e;funext j
    change M j p = 0
    rcases Nat.lt_or_ge j n with l|l
    · have b := e j (List.mem_reverse.mpr (List.mem_range.mpr l))
      simpa using b
    exact a p (by omega) j l
  intro e j _
  have z : M j p = 0 := congrFun e j
  simp [z]

theorem pivotSome (a : Fits M (p+1) n) (e : pivot M n p = some h) :
    h < n ∧ Active h (fun j => M j p) := by
  unfold pivot at e
  have l := List.mem_range.mp (List.mem_reverse.mp (List.mem_of_find?_eq_some e))
  obtain ⟨pos,xs,ys,eq,neg⟩ := List.find?_eq_some_iff_append.mp e
  refine ⟨l,of_decide_eq_true pos,?_⟩
  intro j hi
  rcases Nat.lt_or_ge j n with u|u
  · have pw : (List.range n).reverse.Pairwise (· > ·) :=
      List.pairwise_reverse.mpr List.pairwise_lt_range
    have t := List.mem_reverse.mpr (List.mem_range.mpr u)
    rw [eq,List.mem_append,List.mem_cons] at t
    rw [eq,List.pairwise_append,List.pairwise_cons] at pw
    have f := t.resolve_right (fun b => b.elim (Nat.ne_of_gt hi)
      (fun m => Nat.lt_asymm hi (pw.2.1.1 j m)))
    simpa using neg j f
  exact a p (by omega) j u

def ancestor (M : Rows) (r x j : Nat) : Bool :=
  (walk (parent M j) (x+1) x).contains r

theorem ancestorIff : ancestor M r x j = true ↔ r ∈ path M (j+1) x := by
  rw [ancestor,List.contains_iff_mem,anEq]

#print axioms parentEq
#print axioms anEq
end BHM.Engine
