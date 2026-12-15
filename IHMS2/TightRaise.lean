import IHMS2.MountainPath

namespace IHMS2.Copies
open Spine

variable {M : Rows} {x y z r s h i j p k w : Nat}

def tight (M : Rows) (h p : Nat) : Rows := fun j x =>
  if x = p then if j < h then M j p else if j = h then M j p + 1 else 0 else M j x

theorem unchanged (M : Rows) (h p : Nat) : Unchanged (tight M h p) M h p :=
  ⟨fun _ l _ => if_neg (Nat.ne_of_lt l),fun _ l => by simp [tight,l]⟩

theorem keepPath (l : x < p ∨ j ≤ h) :
    path (tight M h p) j x = path M j x := by
  apply pathEq
  intro a la b lb
  by_cases e : b = p
  · subst b; exact (unchanged M h p).below a (by omega)
  exact if_neg e

theorem keepDad (l : x < p ∨ j < h) :
    dad (tight M h p) j x = dad M j x := by
  unfold dad; rw [keepPath (by omega : x < p ∨ j+1 ≤ h)]

theorem dadOfGap (n : s ∈ past M h p) (a : M h s + 1 = M h p)
    (hi : ∀ x ∈ past M h p, s < x → M h s < M h x) :
    dad M h p = some s := by
  obtain ⟨t,b⟩ := pastPair n
  have pw := ordered M h p
  rw [pathEnd M h p,b,List.pairwise_append,List.pairwise_append] at pw
  have high : Above (M h) (M h s) (t ++ [p]) := by
    rw [above_append]
    refine ⟨fun x m => hi _ (by rw [b];exact List.mem_append_right _ m)
      (pw.1.2.2 _ (memLast _ _ _) _ m),?_⟩
    simp [Above,← a]
  have m : s ∈ path M (h+1) p := by
    rw [path,pathEnd M h p,b,pathEnd M h s,List.append_assoc,List.append_assoc,
      List.singleton_append,survive _ _ high]
    have d := memLast M (h+1) s
    rw [path,pathEnd M h s] at d
    exact List.mem_append_left _ d
  exact immediate (pastMem.mpr ⟨m,(pastMem.mp n).2⟩) (by omega)

theorem tightDad (g : Mountain M p) (u : Nearest M h s p) :
    dad (tight M h p) h p = some s := by
  have same : past (tight M h p) h p = past M h p := by
    unfold past; rw [keepPath (.inr (Nat.le_refl _))]
  have eq := u.1.chain.rank (g.canon h)
  apply dadOfGap
  · rw [same]; exact pastMem.mpr ⟨u.1.chain.1,u.2.1⟩
  · simp [tight,Nat.ne_of_lt u.2.1,eq]
  intro x m l
  rw [same] at m
  rw [(unchanged M h p).pre _ u.2.1,(unchanged M h p).pre _ (pastMem.mp m).2,eq]
  exact rankGap g u m l

theorem dadWhenZero (m : M j p = 0) : dad M j p = none := by
  cases e : dad M j p with
  | none => rfl
  | some x =>
    obtain ⟨l,k⟩ := dadPath e
    have a := insideRank l (memLast M j p) k
    omega

theorem tightCanonical (g : Mountain M p) (u : Nearest M h s p) (j : Nat) :
    Canonical (tight M h p) j p := by
  intro x l
  have old (q : x < p ∨ j < h) :
      tight M h p j x = M j x →
      tight M h p j x = (dad (tight M h p) j x).elim 0
        (fun r => tight M h p j r + 1) := by
    intro keep
    rw [keep,keepDad q,g.canon j x l]
    cases a : dad M j x with
    | none => rfl
    | some r =>
      have rt := Nat.lt_of_lt_of_le (dadPath a).2 l
      simp [(unchanged M h p).pre r rt]
  rcases Nat.lt_or_eq_of_le l with low|eq
  · exact old (.inl low) ((unchanged M h p).pre x low _)
  subst x
  rcases Nat.lt_trichotomy j h with low|eq|high
  · exact old (.inr low) ((unchanged M h p).below j low)
  · subst j
    rw [tightDad g u]
    simp [tight,Nat.ne_of_lt u.2.1,u.1.chain.rank (g.canon h)]
  have z : tight M h p j p = 0 := by simp [tight,Nat.not_lt_of_ge (Nat.le_of_lt high),Nat.ne_of_gt high]
  rw [dadWhenZero z,z]; rfl

#print axioms tightCanonical

theorem table (g : Mountain M p) (u : Nearest M h s p) :
    InR (tight M h p) h p s x ↔ Match M h x p ∧ x < p := by
  have e := tightDad g u
  have a := (unchanged M h p).pre
  have ss := u.2.1
  have low (l : x < p) : InR (tight M h p) h p s x ↔ Match M h x p := by
    have same : dad (tight M h p) h x = dad (tight M h p) h s ↔
        dad M h x = dad M h p := by
      rw [keepDad (.inl l),keepDad (.inl ss),u.1.chain.2]
    have eq : TailEq (tight M h p) h x s ↔ TailEq M h x p := by
      unfold TailEq
      exact ⟨fun t j v => by rw [← u.1.tail j v,← a _ l,← a _ ss]; exact t j v,
        fun t j v => by rw [a _ l,a _ ss,u.1.tail j v]; exact t j v⟩
    rw [InR,Tmp,same,eq,keepPath (.inr (Nat.le_refl _))]
    exact ⟨fun t => ⟨⟨t.1.2,t.1.1⟩,t.2⟩,fun t => ⟨⟨t.chain.2,t.chain.1⟩,t.tail⟩⟩
  constructor
  · intro m
    have l := (m.1.candidate (tightCanonical g u _) e).1
    exact ⟨(low l).mp m,l⟩
  exact fun ⟨m,l⟩ => (low l).mpr m

structure Obstacle (M : Rows) (h p j x : Nat) : Prop where
  low : j < h
  early : x < p
  pair : ChainPair M j x p
  through : ∀ i, j < i → i ≤ h → M i x = M i p

theorem lowObstacle (g : Mountain M p) (u : Nearest M h s p)
    (bad : ¬ Mountain (tight M h p) p) : ∃ j x, Obstacle M h p j x := by
  apply Classical.byContradiction
  intro no
  refine bad ⟨tightCanonical g u,?_⟩
  intro j x y l pair k hi eq
  have le := pathLimit pair.1
  have pre := (unchanged M h p).pre
  rcases Nat.lt_or_eq_of_le l with old|new
  · have xl := Nat.lt_of_le_of_lt le old
    have a : ChainPair M j x y := by
      unfold ChainPair at pair
      rw [keepPath (.inl old),keepDad (.inl xl),keepDad (.inl old)] at pair
      exact pair
    simp only [pre _ old,pre _ xl] at eq ⊢
    exact g.law j x y l a k hi eq
  subst y
  rcases Nat.lt_or_eq_of_le le with xl|xl
  · rcases Nat.lt_trichotomy k h with small|same|big
    · have jh := Nat.lt_trans hi small
      unfold ChainPair at pair
      rw [keepPath (.inr (Nat.le_of_lt jh)),keepDad (.inl xl),keepDad (.inr jh)] at pair
      rw [pre _ xl,(unchanged M h p).below k small]
      apply g.law j x p l pair k hi
      intro i a b
      rw [← pre _ xl,← (unchanged M h p).below i (Nat.lt_trans b small)]
      exact eq i a b
    · subst k
      unfold ChainPair at pair
      rw [keepPath (.inr (Nat.le_of_lt hi)),keepDad (.inl xl),keepDad (.inr hi)] at pair
      have oldEq (i) (a : j < i) (b : i < h) : M i x = M i p := by
        rw [← pre _ xl,← (unchanged M h p).below i b]
        exact eq i a b
      have lwr := g.law j x p l pair h hi oldEq
      have ne : M h x ≠ M h p := by
        intro he
        exact no ⟨j,x,hi,xl,pair,fun i a b =>
          (Nat.lt_or_eq_of_le b).elim (oldEq i a) (fun t => by rw [t];exact he)⟩
      rw [pre _ xl]
      simpa [tight] using (show M h p + 1 ≤ M h x by omega)
    have zero : tight M h p k p = 0 := by
      simp [tight,Nat.not_lt_of_ge (Nat.le_of_lt big),Nat.ne_of_gt big]
    rw [zero]; exact Nat.zero_le _
  subst x; exact Nat.le_refl _

#print axioms table
#print axioms lowObstacle

theorem Obstacle.profile (g : Mountain M p) (u : Nearest M h s p)
    (d : Obstacle M h p j x) : Match M j x p := by
  have lower := g.law j x p (Nat.le_refl _) d.pair
  have eqp := pastHigher (sharedPast d.pair.2) (show j+1 ≤ h from d.low)
    (fun i a b => d.through i a (Nat.le_of_lt b))
  have eqh := pastHigher (sharedPast d.pair.2) (show j+1 ≤ h+1 from Nat.le_succ_of_le d.low)
    (fun i a b => d.through i a (Nat.le_of_lt_succ b))
  have before : s ∈ past M h x := eqp.symm ▸ pastMem.mpr ⟨u.1.chain.1,u.2.1⟩
  have parent : dad M h x = dad M h p := congrArg (fun a => a.getLast?) eqh
  have upper := g.law h s x (Nat.le_of_lt d.early)
    ⟨(pastMem.mp before).1,u.1.chain.2.trans parent.symm⟩
  refine ⟨d.pair,tailEqOfBoth lower ?_⟩
  intro k l eq
  rcases Nat.lt_or_ge h k with high|low
  · rw [← u.1.tail k high]
    exact upper k high (fun i a b => (u.1.tail i a).trans (eq i (Nat.lt_trans d.low a) b))
  exact Nat.le_of_eq (d.through k l low)

theorem peers (d : Match M j x p) (low : j < h) :
    past M h x = past M h p ∧ dad M h x = dad M h p ∧ TailEq M h x p := by
  have a {k} (u : j < k) := pastHigher (sharedPast d.chain.2) (k:=k) u
    (fun i l _ => d.tail i l)
  exact ⟨a low,congrArg (fun t => t.getLast?) (a (k:=h+1) (by omega)),
    fun _ l => d.tail _ (Nat.lt_trans low l)⟩

theorem sameReceivers (d : Match M j x p) (low : j < h) :
    Match M h s x ∧ s < x ↔ Match M h s p ∧ s < p := by
  obtain ⟨a,b,c⟩ := peers d low
  constructor
  · rintro ⟨m,l⟩
    have t := pastMem.mpr ⟨m.chain.1,l⟩
    rw [a] at t
    exact ⟨⟨⟨(pastMem.mp t).1,m.chain.2.trans b⟩,fun k u => (m.tail k u).trans (c k u)⟩,
      (pastMem.mp t).2⟩
  rintro ⟨m,l⟩
  have t := pastMem.mpr ⟨m.chain.1,l⟩
  rw [← a] at t
  exact ⟨⟨⟨(pastMem.mp t).1,m.chain.2.trans b.symm⟩,fun k u =>
    (m.tail k u).trans (c k u).symm⟩,(pastMem.mp t).2⟩

theorem sameNearest (d : Match M j x p) (low : j < h)
    (near : Nearest M h s p) : Nearest M h s x := by
  obtain ⟨m,l⟩ := (sameReceivers d low).mpr ⟨near.1,near.2.1⟩
  refine ⟨m,l,fun y n a => ?_⟩
  obtain ⟨q,b⟩ := (sameReceivers d low).mp ⟨n,a⟩
  exact near.2.2 _ q b

#print axioms Obstacle.profile
#print axioms sameNearest

def Testimony (M : Rows) (w : Nat) :=
  ∀ h p, 0 < h → p < w → Mountain (tight M h p) p → Accept (tight M h p) M h p w

theorem raisedWitness {b : Nat → Nat} (shape : Lengths M w b)
    (proof : Testimony M w) (pw : p < w) (ph : 0 < h)
    (g : Mountain M p) (u : Nearest M h s p) (legal : Mountain (tight M h p) p) :
    ∃ z, Match M h z p ∧ z < p ∧ ConeLT M h b p z ∧
      ∀ r, Match M h r p → r < s → Block M (tight M h p) h p s b r → r < z := by
  obtain ⟨z,m,big,high⟩ := barrierWitness (legal.canon h) (tightDad g u)
    (unchanged M h p) ph pw shape (proof h p ph pw legal)
  obtain ⟨a,l⟩ := (table g u).mp m
  exact ⟨z,a,l,big,fun r n low =>
    high _ ((table g u).mpr ⟨n,Nat.lt_trans low u.2.1⟩) low⟩

#print axioms raisedWitness

end IHMS2.Copies
