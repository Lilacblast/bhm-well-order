import BHM.FlatRoll

namespace IHMS2.Copies
open Columns Spine Field Letter
variable {M N Y : Rows} {a b c d h i j k m n p q r s t u v w x y z : Nat} {A B C D : Codes}

open Classical in
noncomputable def bhRoots (Y : Rows) (h p s : Nat) :=
  ((List.range (p+1)).filter fun r => decide (Tmp Y h p s r)).reverse

theorem bhRootsMem : r ∈ bhRoots Y h p s ↔ Tmp Y h p s r := by
  simp only [bhRoots,List.mem_reverse,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨fun m => m.2,fun m => ⟨Nat.lt_succ_of_le (pathLimit m.2),m⟩⟩

theorem bhRootsOrdered (Y : Rows) (h p s : Nat) :
    (bhRoots Y h p s).Pairwise (· > ·) := by
  unfold bhRoots
  rw [List.pairwise_reverse]
  exact List.Pairwise.sublist List.filter_sublist List.pairwise_lt_range

theorem bhRootsFirst (can : Canonical Y h p) (e : dad Y h p = some s) :
    ∃ xs, bhRoots Y h p s = s::xs := by
  have m := bhRootsMem.mpr (ordinaryRoot e).1
  have pw := bhRootsOrdered Y h p s
  cases u : bhRoots Y h p s with
  | nil => rw [u] at m; contradiction
  | cons x xs =>
    have q : x ∈ bhRoots Y h p s := u.symm ▸ List.mem_cons_self
    have l := (bhRootsMem.mp q).bound can e
    rw [u] at pw m
    rcases List.mem_cons.mp m with g|t
    · exact ⟨xs,by rw [g]⟩
    exact False.elim (Nat.not_lt_of_le l ((List.pairwise_cons.mp pw).1 _ t))


def BPicked (Y : Rows) (h p s r : Nat) :=
  ∃ xs, bhRoots Y h p s = s::xs ∧ r = initial Y h p s xs

theorem BPicked.tmp (pick : BPicked Y h p s r) : Tmp Y h p s r := by
  obtain ⟨xs,a,rfl⟩ := pick
  have ord := bhRootsOrdered Y h p s
  rw [a] at ord
  apply bhRootsMem.mp
  rw [a]
  exact (initialSpec ord).1

theorem rootList (o : Ahead Y M p h) (e : dad Y h p = some s)
    (g : Solid Y p) (u : Near M h s p) :
    Tmp Y h p s r ↔ Mate M h r s := by
  have l := u.2.1
  constructor
  · intro m
    have b := m.bound (g.canon h) e
    have rp : r < p := by omega
    have a := m.2
    rw [o.path] at a
    refine ⟨⟨comparable a u.1.chain.1 b,?_⟩⟩
    rw [← o.1.dadEq rp,← o.1.dadEq l,m.1]
  intro m
  have b := m.le
  have rp : r < p := by omega
  refine ⟨?_,?_⟩
  · rw [o.1.dadEq rp,o.1.dadEq l,m.chain.2]
  rw [o.path];exact (m.join u.1).chain.1

theorem traceCap (o : Ahead Y M p h) (e : dad Y h p = some s)
    (top : ∀ j, h < j → Y j p = 0) :
    Twin (trace Y h s) (bar M h s p) (p-s+1) := by
  have l := (dadPath e).2
  intro i m j
  unfold bar
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ m) with t|t
  · rw [← (gateBefore _ _ _).cell (.inl t)]
    exact traceEq o.1 (by omega) _
  subst i
  have pos : p-s ≠ 0 := by omega
  rcases Nat.lt_trichotomy j h with a|a|a
  · rw [← (gateBefore _ _ _).cell (.inr ⟨rfl,a⟩)]
    have f : dad Y j p = dad M j p := by
      unfold dad;rw [pathEq (R:=Y) (S:=M) (by
        intro k v x b
        rcases Nat.lt_or_eq_of_le b with lt|eq
        · exact o.1 _ lt _
        subst x;exact o.2 _ (by omega))]
    simp [trace,Nat.add_sub_of_le (Nat.le_of_lt l),ptr,f]
  · subst j;rw [gateAt];simp [trace,pos,Nat.add_sub_of_le (Nat.le_of_lt l),ptr,e,indexOf,edge]
  rw [gateLater (show BeforeCell (p-s) h (p-s) j from .inr ⟨rfl,a⟩)]
  simp [trace,pos,Nat.add_sub_of_le (Nat.le_of_lt l),ptr,dadWhenZero (top _ a),indexOf,edge]

theorem smallIff (o : Ahead Y M p h) (e : dad Y h p = some s)
    (top : ∀ j, h < j → Y j p = 0) (g : Solid Y p)
    (m : Tmp Y h p s r) (l : r < s) :
    small Y h p s r ↔ Loses (trace M h r) (bar M h s p) := by
  have sp := (dadPath e).2
  have a : Twin (trace Y h r) (trace M h r) (p-s+1) :=
    fun _ fit => traceEq o.1 (by omega)
  have b := traceCap o e top
  rw [smallTrace g e m l]
  exact ⟨fun low => (low.switch a b).whole,fun low => (gateLoss low).switch a.flip b.flip⟩

theorem excludedSource {f : Nat → Prop} {xs : List Nat} (l : u < excluded f xs) :
    ∃ v, v ∈ xs ∧ u ≤ v ∧ f v ∧ excluded f xs = v+1 := by
  induction xs with
  | nil => simp [excluded] at l
  | cons v xs ih =>
    rw [excluded] at l ⊢
    by_cases b : f v
    · rw [if_pos b] at l ⊢
      exact ⟨v,List.mem_cons_self,by omega,b,rfl⟩
    rw [if_neg b] at l ⊢
    obtain ⟨t,m,a,q,z⟩ := ih l
    exact ⟨t,List.mem_cons_of_mem _ m,a,q,z⟩


theorem isChoice (g : Solid Y p) (e : dad Y h p = some s)
    (o : Ahead Y M p h) (top : ∀ j, h < j → Y j p = 0)
    (u : Near M h s p) (pick : BPicked Y h p s r) (pos : 0 < h) :
    Choice M h s (bar M h s p) r := by
  have m := pick.tmp
  have mem : ∀ z, Tmp Y h p s z ↔ Mate M h z s := fun _ => rootList o e g u
  obtain ⟨xs,arr,rfl⟩ := pick
  have ord := bhRootsOrdered Y h p s
  rw [arr] at ord
  have list (z) : z ∈ s::xs ↔ Tmp Y h p s z := by rw [← arr,bhRootsMem]
  obtain ⟨start,bound,first⟩ := initialSpec (Y:=Y) (p:=p) (h:=h) ord
  refine ⟨(mem _).mp m,by omega,?_,?_⟩
  · intro _ v n b l t
    have inside := (mem v).mpr n
    exact Nat.not_lt_of_ge (Nat.le_trans bound b)
      (excludedHit ord ((list _).mpr inside) ((smallIff o e top g inside l).mpr t))
  intro _ v n l
  have z := Nat.lt_of_not_ge (fun t =>
    Nat.not_le_of_gt l (first _ ((list _).mpr ((mem v).mpr n)) t))
  obtain ⟨b,mb,le,low,cut⟩ := excludedSource z
  have root := (list _).mp mb
  have lt : b < s := by
    refine Nat.lt_of_le_of_ne (root.bound (g.canon h) e) ?_
    intro eq;subst b;exact matIrrefl low
  exact ⟨b,(mem _).mp root,le,by omega,(smallIff o e top g root lt).mp low⟩

#print axioms isChoice
end IHMS2.Copies
