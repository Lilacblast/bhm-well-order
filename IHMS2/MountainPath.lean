import IHMS2.PhysicalRoots

/- The preceding part of each path. Two siblings have equal preceding
paths and the same holds one level up if the next fields agree. -/
namespace IHMS2.Copies
open Spine

variable {Y M : Rows} {x y z r s h i j p k w : Nat}

def past (M : Rows) (h p : Nat) := (path M h p).dropLast

theorem pathEnd (M : Rows) (h p : Nat) : path M h p = past M h p ++ [p] := by
  obtain ⟨t,e⟩ := last M h p
  unfold past; rw [e,List.dropLast_concat]

theorem pastMem : x ∈ past M h p ↔ x ∈ path M h p ∧ x < p := by
  have pw := ordered M h p
  rw [pathEnd M h p,List.pairwise_append] at pw
  rw [pathEnd M h p,List.mem_append,List.mem_singleton]
  exact ⟨fun m => ⟨.inl m,pw.2.2 x m _ List.mem_cons_self⟩,
    fun ⟨m,d⟩ => m.resolve_right (Nat.ne_of_lt d)⟩

theorem pastPair (m : s ∈ past M h p) :
    ∃ t, past M h p = path M h s ++ t := by
  obtain ⟨a,b⟩ := before (pastMem.mp m).1
  have f := (pastMem.mp m).2
  have ne : a ≠ [] := by
    intro d
    rw [d,List.append_nil] at b
    have h := memLast M h p
    rw [b] at h
    exact Nat.not_le_of_lt f (pathLimit h)
  exact ⟨a.dropLast, by unfold past; rw [b,List.dropLast_append_of_ne_nil ne]⟩

theorem atDad (e : dad M h p = some s) : past M (h+1) p = path M (h+1) s := by
  have m := (pastMem.mp (show s ∈ past M (h+1) p from List.mem_of_getLast? e))
  obtain ⟨a,b⟩ := pastPair (pastMem.mpr m)
  change (past M (h+1) p).getLast? = _ at e
  rw [b,List.getLast?_append] at e
  cases u : a.getLast? with
  | none => rw [List.getLast?_eq_none_iff.mp u] at b; simpa using b
  | some z =>
    rw [u] at e
    have eq : z = s := Option.some.inj e
    subst z
    have f := ordered M (h+1) p
    rw [pathEnd M _ p,b,List.pairwise_append,List.pairwise_append] at f
    exact False.elim (Nat.lt_irrefl _ (f.1.2.2 _ (memLast _ _ _) _ (List.mem_of_getLast? u)))

theorem sharedPast (e : dad M h x = dad M h y) :
    past M (h+1) x = past M (h+1) y := by
  cases d : dad M h y with
  | none =>
    rw [List.getLast?_eq_none_iff.mp (show (past M (h+1) x).getLast? = none from e.trans d),
        List.getLast?_eq_none_iff.mp (show (past M (h+1) y).getLast? = none from d)]
  | some s => exact (atDad (e.trans d)).trans (atDad d).symm

theorem beforeEnd {T : Type} (f : T → Nat) (t : List T) (x : T) :
    records f (t ++ [x]) = (records f t).filter (fun y => decide (f y < f x)) ++ [x] := by
  induction t with
  | nil => simp [singleton,records]
  | cons v t ih =>
    have a : Above f (f v) [x] ↔ f v < f x := by simp [Above]
    rw [List.cons_append,records,ih,records]
    simp only [above_append,a]
    by_cases b : Above f (f v) t
    · by_cases c : f v < f x <;> simp [b,c]
    simp [b]

theorem pastNext (M : Rows) (h p : Nat) :
    past M (h+1) p = (records (M h) (past M h p)).filter
      (fun y => decide (M h y < M h p)) := by
  unfold past
  rw [path,pathEnd M h p,beforeEnd,List.dropLast_concat]
  simp [past]

theorem pastHigher (a : past M j x = past M j y)
    (l : j ≤ k) (eq : ∀ i, j ≤ i → i < k → M i x = M i y) :
    past M k x = past M k y := by
  induction k with
  | zero => rw [Nat.le_zero.mp l] at a; exact a
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le l with b|b
    · have c := Nat.le_of_lt_succ b
      rw [pastNext,pastNext,ih c (fun i u v => eq _ u (by omega)),eq k c (by omega)]
    rw [← b]; exact a

#print axioms pastHigher

theorem retainedAlong (m : r ∈ path M (h+1) x) (n : y ∈ path M h x) (l : r ≤ y) :
    r ∈ path M (h+1) y := by
  obtain ⟨u,eq⟩ := before n
  have v := ordered M h x
  rw [eq,List.pairwise_append] at v
  rw [path,eq] at m
  have drop : r ∉ u := fun e => Nat.not_lt_of_le l (v.2.2 _ (memLast _ _ _) _ e)
  have sub {T : Type} (f : T → Nat) (a b : List T) {v : T} (d : v ∉ b)
      (m : v ∈ records f (a++b)) : v ∈ records f a := by
    induction a with
    | nil => exact False.elim (d (mem_of_records m))
    | cons z a ih =>
      rw [List.cons_append,records] at m
      rw [records]
      split
      next e =>
        split at m
        · exact List.mem_cons.mpr ((List.mem_cons.mp m).imp id ih)
        exact List.mem_cons_of_mem _ (ih m)
      next e =>
        rw [if_neg (fun b' => e ((above_append.mp b').1))] at m
        exact ih m
  exact sub _ _ _ drop m

theorem immediate (m : r ∈ past M (h+1) p) (d : M h p ≤ M h r + 1) :
    dad M h p = some r := by
  obtain ⟨t,e⟩ := pastPair m
  have empty : t = [] := by
    cases g : t with
    | nil => rfl
    | cons z t =>
      have v : z ∈ past M (h+1) p := by rw [e,g]; simp
      obtain ⟨u,l⟩ := pastMem.mp v
      have pw := ordered M (h+1) p
      rw [pathEnd M _ p,e,g,List.pairwise_append,List.pairwise_append] at pw
      have a := pw.1.2.2 _ (memLast _ _ _) _ List.mem_cons_self
      have b := insideRank (pastMem.mp m).1 (priorRows u (Nat.le_succ h)) a
      have c := insideRank u (memLast M h p) l
      omega
  change (past M (h+1) p).getLast? = some r
  rw [e,empty,List.append_nil,pathEnd M _ r]
  simp

theorem noParentZero (can : Canonical M h p) (l : y ≤ p) (zero : M h y = 0) :
    dad M h y = none := by
  have eq := can y l
  cases g : dad M h y with
  | none => rfl
  | some z => simp [g,zero] at eq

theorem noDip (can : Canonical M h p) (n : y ∈ path M h p)
    (lo : s ≤ y) (eq : dad M h s = dad M h p) :
    M h p ≤ M h y ∧ (M h y = M h p → dad M h y = dad M h p) := by
  have same := can p (Nat.le_refl _)
  cases e : dad M h p with
  | none =>
    simp [e] at same
    exact ⟨by omega,fun q => noParentZero can (pathLimit n) (q.trans same)⟩
  | some r =>
    have l := (dadPath (eq.trans e)).2
    have m := retainedAlong (dadPath e).1 n (show r ≤ y by omega)
    have v := insideRank m (memLast M h y) (by omega)
    simp [e] at same
    exact ⟨by omega,fun q => immediate (pastMem.mpr ⟨m,by omega⟩) (by omega)⟩

#print axioms noDip

def OrderedTail (M : Rows) (h x y : Nat) :=
  ∀ k, h < k → (∀ j, h < j → j < k → M j x = M j y) → M k y ≤ M k x

theorem tailEqOfBoth (a : OrderedTail M h x y) (b : OrderedTail M h y x) :
    TailEq M h x y := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro l
    exact Nat.le_antisymm (b k l (fun j u v => (ih j v u).symm))
      (a k l (fun j u v => ih j v u))

def ChainPair (M : Rows) (h x y : Nat) :=
  x ∈ path M h y ∧ dad M h x = dad M h y

structure Mountain (M : Rows) (p : Nat) : Prop where
  canon : ∀ j, Canonical M j p
  law : ∀ j x y, y ≤ p → ChainPair M j x y → OrderedTail M j x y

theorem Mountain.shorter (g : Mountain M p) (fit : y ≤ p) :
    Mountain M y :=
  ⟨fun j x l => g.canon j x (Nat.le_trans l fit),
    fun j x z l => g.law j x z (Nat.le_trans l fit)⟩

theorem ChainPair.rank (m : ChainPair M h x y) (can : Canonical M h y) :
    M h x = M h y := by
  rw [can x (pathLimit m.1),can y (Nat.le_refl _),m.2]

structure Match (M : Rows) (h x y : Nat) : Prop where
  chain : ChainPair M h x y
  tail : TailEq M h x y

theorem Match.self (M : Rows) (h x : Nat) : Match M h x x :=
  ⟨⟨memLast M h x,rfl⟩,fun _ _ => rfl⟩

theorem Match.join (m : Match M h x y) (n : Match M h y z) :
    Match M h x z :=
  ⟨⟨transit m.chain.1 n.chain.1,m.chain.2.trans n.chain.2⟩,
    fun j l => (m.tail j l).trans (n.tail j l)⟩

theorem Match.narrow (m : Match M h x z) (n : Match M h y z) (l : x ≤ y) :
    Match M h x y :=
  ⟨⟨comparable m.chain.1 n.chain.1 l,m.chain.2.trans n.chain.2.symm⟩,
    fun j a => (m.tail j a).trans (n.tail j a).symm⟩

theorem Match.between (g : Mountain M p) (m : Match M h s p)
    (n : y ∈ path M h p) (l : s ≤ y) (eq : M h y = M h p) :
    Match M h y p := by
  have same := (noDip (g.canon h) n l m.chain.2).2 eq
  have first := g.law h s y (pathLimit n)
    ⟨comparable m.chain.1 n l,m.chain.2.trans same.symm⟩
  have pair : ChainPair M h y p := ⟨n,same⟩
  refine ⟨pair,tailEqOfBoth (g.law h y p (Nat.le_refl _) pair) ?_⟩
  intro k u a
  rw [← m.tail k u]
  exact first k u (fun j b c => (m.tail j b).trans (a j b c))

def Nearest (M : Rows) (h s p : Nat) :=
  Match M h s p ∧ s < p ∧ ∀ y, Match M h y p → y < p → y ≤ s

theorem rankGap (g : Mountain M p) (u : Nearest M h s p) (n : y ∈ past M h p)
    (l : s < y) : M h p < M h y := by
  obtain ⟨a,b⟩ := pastMem.mp n
  have v := Nat.le_of_lt l
  have z := (noDip (g.canon h) a v u.1.chain.2).1
  exact Nat.lt_of_le_of_ne z (fun eq =>
    Nat.not_le_of_lt l (u.2.2 y (Match.between g u.1 a v eq.symm) b))

#print axioms rankGap

end IHMS2.Copies
