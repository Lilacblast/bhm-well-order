import IHMS2.CommonBase

/- Actual comparison of the two trial suffixes, including the lifted
last column. The cap itself has no admissibility hypothesis. -/
namespace IHMS2.Copies
open Columns

variable {R S M Y : Rows} {n t h r s p b i : Nat}

theorem sameSlice (e : SameUntil R S n) (l : i < n) (j : Nat) :
    fixed h R j i = fixed h S j i := by
  have a : Live R j i ↔ Live S j i := by
    unfold Live
    rw [pathEq (R:=R) (S:=S) (fun u _ v d => e v (Nat.lt_of_le_of_lt d l) u)]
  have z : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) l
  simp only [fixed,a,e i l,e 0 z]

theorem shortCompare {A B C : Codes} {a b n : Nat}
    (la : n < a) (lb : n < b) (e : ∀ i, i < n → ∀ j, A j i = B j i) :
    Dict A a C n ↔ Dict B b C n := by
  have forward : ∀ {F G : Codes} {f g}, n < f → n < g →
      (∀ i, i < n → ∀ j, F j i = G j i) → Dict F f C n → Dict G g C n := by
    rintro F G f g l k t (⟨z,_⟩|⟨i,j,_,m,⟨pre,q⟩,u⟩)
    · omega
    exact Or.inr ⟨i,j,by omega,m,⟨fun v p a =>
      (t v (by omega) a).symm.trans (pre v p a),fun a p =>
      (t i m a).symm.trans (q a p)⟩,by rw [← t i m j]; exact u⟩
  exact ⟨forward la lb e,forward lb la (fun v l a => (e v l a).symm)⟩

theorem earlyCone {a b c : Nat} (e : SameUntil R S n)
    (short : c ≤ n) (la : c < a) (lb : c < b) (T : Rows) :
    Dict (localCode h R) a (localCode h T) c ↔ Dict (localCode h S) b (localCode h T) c := by
  rw [localDict,localDict]
  exact shortCompare la lb (fun _ l _ => sameSlice e (Nat.lt_of_lt_of_le l short) _)

def Candidate (Y : Rows) (h p r : Nat) := r < p ∧ Earlier (drop Y r) (p-r) h

def trial (Y : Rows) (h p r : Nat) :=
  cols Y 0 p ++ cols (rebase (drop Y r) (p-r) h (drop Y r)) 0 (p-r+1)

theorem anchorAt (Y : Rows) (rp : r ≤ p) :
    anchor (drop Y r) (p-r) = anchor Y p := by
  funext j
  simp [anchor,drop,Nat.add_sub_of_le rp]

theorem Candidate.common (a : Candidate Y h p r) : Common (anchor Y p) h (drop Y r) := by
  rw [← anchorAt Y (Nat.le_of_lt a.1)]
  exact fun j l => baseBelow (a.2 j l)

theorem compareTrial (a : Candidate Y h p r) (c : Candidate Y h p s) :
    MatLT (trial Y h p r) (trial Y h p s) ↔
      Dict (localCode h (drop Y r)) (p-r+1) (localCode h (drop Y s)) (p-s+1) := by
  unfold trial
  rw [samePre,localDict,← commonBase a.common c.common,
    ← sourceEq,← sourceEq,anchorAt Y (Nat.le_of_lt a.1),anchorAt Y (Nat.le_of_lt c.1)]

theorem oldPrefix (e : SameUntil Y M p) (r) :
    SameUntil (drop Y r) (drop M r) (p-r) := by
  intro i l j
  exact e _ (by omega : r+i < p) j

theorem external (a : Candidate Y h p r) (c : Candidate Y h p s)
    (early : r < s) (e : SameUntil Y M p) (len : p-r < n) :
    MatLT (trial Y h p r) (trial Y h p s) ↔
      Dict (localCode h (drop M r)) n (localCode h (drop Y s)) (p-s+1) := by
  have l := c.1
  rw [compareTrial a c]
  exact earlyCone (oldPrefix e r) (by omega) (by omega) (by omega) _

#print axioms compareTrial
#print axioms external

open Classical in
noncomputable def excluded (f : Nat → Prop) : List Nat → Nat
  | [] => 0
  | x::xs => if f x then x+1 else excluded f xs

theorem excludedHit {xs : List Nat} {f : Nat → Prop}
    (ord : xs.Pairwise (· > ·)) (m : r ∈ xs) (l : f r) :
    r < excluded f xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨front,tail⟩ := List.pairwise_cons.mp ord
    rw [excluded]
    split
    · rcases List.mem_cons.mp m with eq|mem
      · omega
      · exact Nat.lt_succ_of_lt (front _ mem)
    · exact ih tail ((List.mem_cons.mp m).resolve_left (fun eq => by subst x; contradiction))

theorem excludedBound {xs : List Nat} {f : Nat → Prop}
    (ahead : ∀ x ∈ xs, x < s) : excluded f xs ≤ s := by
  induction xs with
  | nil => simp [excluded]
  | cons x xs ih =>
    rw [excluded]
    split
    · exact ahead x List.mem_cons_self
    · exact ih (fun y m => ahead y (List.mem_cons_of_mem _ m))

/-- The second loop starts with the first eligible root.
Column indices here start at zero, so the excluded sentinel is encoded by
putting the cut one slot beyond the last rejected index. -/
def choose (cut current : Nat) : List Nat → Nat
  | [] => current
  | x::xs => choose cut (if cut ≤ x then min current x else current) xs

theorem chosen {cut current : Nat} {xs : List Nat} (ok : cut ≤ current) :
    choose cut current xs ∈ current::xs ∧ cut ≤ choose cut current xs ∧
      ∀ x ∈ current::xs, cut ≤ x → choose cut current xs ≤ x := by
  induction xs generalizing current with
  | nil => simp [choose, ok]
  | cons x xs ih =>
    rw [choose]
    let start := if cut ≤ x then min current x else current
    have lo : cut ≤ start := by unfold start; split <;> omega
    have sub : start = current ∨ start = x := by unfold start; split <;> omega
    have hi : start ≤ current ∧ (cut ≤ x → start ≤ x) := by unfold start; split <;> omega
    obtain ⟨m,bnd,least⟩ := ih (current:=start) lo
    refine ⟨?_,bnd,?_⟩
    · rcases List.mem_cons.mp m with e|t
      · rw [e]; rcases sub with t|t <;> simp [t]
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ t)
    · intro z m l
      have hl := least start List.mem_cons_self lo
      rcases List.mem_cons.mp m with eq|m
      · subst z; exact Nat.le_trans hl hi.1
      rcases List.mem_cons.mp m with eq|m
      · subst z; exact Nat.le_trans hl (hi.2 l)
      exact least _ (List.mem_cons_of_mem _ m) l

def SameColumn (Y : Rows) (x y : Nat) := ∀ j, Y j x = Y j y

open Classical in
noncomputable def bias (Y : Rows) (v : Nat) : List Nat → Nat
  | [] => v
  | x::xs => bias Y (if SameColumn Y v x then max v x else v) xs

theorem biased (Y : Rows) (v : Nat) (xs : List Nat) :
    bias Y v xs ∈ v::xs ∧ v ≤ bias Y v xs ∧ SameColumn Y v (bias Y v xs) := by
  induction xs generalizing v with
  | nil => simp [bias, SameColumn]
  | cons x xs ih =>
    rw [bias]
    split
    next eq =>
      obtain ⟨m,l,c⟩ := ih (max v x)
      refine ⟨?_,by omega,?_⟩
      · rcases List.mem_cons.mp m with e|t
        · rw [e]; simp only [List.mem_cons]; omega
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ t)
      · intro j
        rw [← c j]
        rcases Nat.le_total v x with a|a
        · rw [Nat.max_eq_right a]; exact eq _
        rw [Nat.max_eq_left a]
    · obtain ⟨m,l,c⟩ := ih v
      exact ⟨(List.mem_cons.mp m).elim (fun a => List.mem_cons.mpr (.inl a))
        (fun t => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ t)),l,c⟩

def small (Y : Rows) (h p s x : Nat) := MatLT (trial Y h p x) (trial Y h p s)

noncomputable def initial (Y : Rows) (h p s : Nat) (xs : List Nat) :=
  choose (excluded (small Y h p s) (s::xs)) s xs

noncomputable def selected (Y : Rows) (h p s : Nat) (xs : List Nat) :=
  bias Y (initial Y h p s xs) (s::xs)

variable {xs : List Nat}

theorem initialSpec (ord : (s::xs).Pairwise (· > ·)) :
    let cut := excluded (small Y h p s) (s::xs)
    let z := initial Y h p s xs
    z ∈ s::xs ∧ cut ≤ z ∧ ∀ x ∈ s::xs, cut ≤ x → z ≤ x := by
  apply chosen
  rw [excluded,if_neg (show ¬small Y h p s s from matIrrefl)]
  exact excludedBound (List.pairwise_cons.mp ord).1

theorem selectedSpec (ord : (s::xs).Pairwise (· > ·)) :
    let z := selected Y h p s xs
    z ∈ s::xs ∧ ∀ x ∈ s::xs, small Y h p s x → x < z := by
  obtain ⟨m,l,_⟩ := initialSpec (Y:=Y) (h:=h) (p:=p) ord
  obtain ⟨mb,lb,_⟩ := biased Y (initial Y h p s xs) (s::xs)
  exact ⟨(List.mem_cons.mp mb).elim (fun e => by unfold selected; rw [e]; exact m) id,
    fun _ mem b => Nat.lt_of_lt_of_le (excludedHit ord mem b) (Nat.le_trans l lb)⟩

theorem selectionBlock (ord : (s::xs).Pairwise (· > ·))
    (eligible : ∀ x ∈ s::xs, Candidate Y h p x)
    (inc : r ∈ xs) (e : SameUntil Y M p) (len : p-r < n)
    (lower : Dict (localCode h (drop M r)) n (localCode h (drop Y s)) (p-s+1)) :
    r < selected Y h p s xs := by
  have m := List.mem_cons_of_mem s inc
  exact (selectedSpec ord).2 r m ((external (eligible r m)
    (eligible _ List.mem_cons_self) ((List.pairwise_cons.mp ord).1 _ inc) e len).mpr lower)

#print axioms selectedSpec
#print axioms selectionBlock

structure Unchanged (Y M : Rows) (h p : Nat) : Prop where
  pre : SameUntil Y M p
  below : ∀ j, j < h → Y j p = M j p

theorem Candidate.original (a : Candidate Y h p r) (e : Unchanged Y M h p) :
    Candidate M h p r := by
  refine ⟨a.1,fun j l => ?_⟩
  have u := a.1
  have same : path (drop Y r) (j+1) (p-r) = path (drop M r) (j+1) (p-r) := by
    apply pathEq
    intro k q i d
    unfold drop
    rcases Nat.lt_or_eq_of_le (show r + i ≤ p by omega) with v|v
    · exact e.pre _ v k
    rw [v]; exact e.below k (by omega)
  unfold Live
  rw [← same]
  exact a.2 j l

def SubtreeSize (M : Rows) (p n len : Nat) :=
  0 < len ∧ len ≤ n ∧ (len < n → M 0 (p+len) ≤ M 0 p)

theorem atSelected {len} (ph : 0 < h) (ord : (s::xs).Pairwise (· > ·))
    (eligible : ∀ x ∈ s::xs, Candidate Y h p x)
    (e : Unchanged Y M h p) (size : SubtreeSize M p n len) (b : Nat → Nat)
    (long : ∀ x ∈ s::xs, len < b x) (P : Matrix) :
    let z := selected Y h p s xs
    (∃ k, Covers P (drop M z) (p-z) h n k) ↔
      Dict (localCode h (drop M p)) len (localCode h (drop M z)) (b z) := by
  let z := selected Y h p s xs
  have m : z ∈ s::xs := (selectedSpec ord).1
  obtain ⟨lt,src⟩ := (eligible z m).original e
  have sh : z+(p-z) = p := by omega
  have d : drop (drop M z) (p-z) = drop M p := by
    funext j i; simp only [drop,← Nat.add_assoc,sh]
  have leaving : len < n → drop M z 0 (p-z+len) ≤ drop M z 0 (p-z) := by
    simp only [drop,← Nat.add_assoc,sh]
    exact size.2.2
  have t := exactCoverage P (by omega : p-z ≠ 0) src ph size.1 (long z m) size.2.1 leaving
  rw [d] at t
  exact t

/-- If the earlier cap comparison excludes r and no later candidate
covers, the accepted-prefix alternative must fail at the selected root. -/
theorem failedBarrier {len} (ph : 0 < h) (ord : (s::xs).Pairwise (· > ·))
    (eligible : ∀ x ∈ s::xs, Candidate Y h p x)
    (e : Unchanged Y M h p) (size : SubtreeSize M p n len) (b : Nat → Nat)
    (long : ∀ x ∈ s::xs, len < b x) (P : Matrix) (inc : r ∈ xs) (full : p-r < b r)
    (block : Dict (localCode h (drop M r)) (b r) (localCode h (drop Y s)) (p-s+1))
    (noLater : ∀ x ∈ s::xs, r < x →
      ¬ Dict (localCode h (drop M p)) len (localCode h (drop M x)) (b x)) :
    let z := selected Y h p s xs
    r < z ∧ ∀ k, MatLT (expanded P (drop M z) (p-z) h k) (target P (drop M z) (p-z) n) := by
  have beyond := selectionBlock ord eligible inc e.pre full block
  refine ⟨beyond,fun k => ?_⟩
  apply Classical.byContradiction
  intro cover
  exact noLater _ (selectedSpec ord).1 beyond
    ((atSelected ph ord eligible e size b long P).mp ⟨k,cover⟩)

#print axioms atSelected
#print axioms failedBarrier

end IHMS2.Copies
