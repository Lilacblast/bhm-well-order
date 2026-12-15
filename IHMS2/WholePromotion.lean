import IHMS2.OuterGate

namespace IHMS2.Marked
open Copies Spine Field Letter

variable {R S : Rows} {T U : Sheet} {x y z r s h i j p k w t : Nat}

theorem readyEq (same : path R j t = path S j t)
    (raw : ∀ i, i < t → R j i = S j i) : ready R j t ↔ ready S j t := by
  have low (i) (l : i < t) (on : i ∈ path R j t) : Live R j i ↔ Live S j i := by
    have ok : i ∈ path S j t := same ▸ on
    obtain ⟨a,m⟩ := before on
    obtain ⟨b,n⟩ := before ok
    have cut (V : Rows) (u : List Nat) (e : path V j t = path V j i ++ u) :
        (path V j t).filter (· ≤ i) = path V j i := by
      have d := ordered V j t
      rw [e,List.pairwise_append] at d
      have p : (path V j i).filter (· ≤ i) = path V j i :=
        List.filter_eq_self.mpr (fun _ g => decide_eq_true (pathLimit g))
      have q : u.filter (· ≤ i) = [] := List.filter_eq_nil_iff.mpr
        (fun _ g => by simp [d.2.2 _ (memLast _ _ _) _ g])
      rw [e,List.filter_append,p,q,List.append_nil]
    have e := (cut _ _ m).symm.trans (by rw [same,cut _ _ n])
    unfold Live
    rw [path,path,← e]
    have eq : records (R j) (path R j i) = records (S j) (path R j i) := by
      apply recordsOn
      intro u a v b
      rw [raw _ (Nat.lt_of_le_of_lt (pathLimit a) l),raw _ (Nat.lt_of_le_of_lt (pathLimit b) l)]
    rw [eq]
  unfold ready
  rw [← same]
  exact and_congr_right (fun _ => forall_congr' fun i => forall_congr' fun m =>
    forall_congr' fun l => low i l m)

theorem signOfShift (a : Letter) {l r : Letter} (ol : old s l) (oR : old s r)
    (pl : Field.raw l) (pr : Field.raw r) :
    Agrees (shift s (level a) l) (shift s (level a) r) l r := by
  have e := shiftLt (a:=level a) ol oR pl pr
  have f := shiftLt (a:=level a) oR ol pr pl
  exact ⟨sameLetter e f,e⟩

theorem entire (a : plain T) (b : plain U) (ox : stocked T s) (oy : stocked U s)
    (eq : T h x = U h y) :
    Exact (code (move T h x s) 0 x) (code (move U h y s) 0 y)
      (code T 0 x) (code U 0 y) := by
  intro t j e
  simp only [rawGE (Nat.zero_le _)] at *
  by_cases lo : j = h
  · subst j
    by_cases z : t = 0
    · subst t;simp [move,eq,show ¬ lt (U h y) (U h y) from fun g => apart _ _ g rfl,
        show ¬ lt (num 0) (num 0) from fun g => apart _ _ g rfl]
    have same : path (drop (keys T) x) h t = path (drop (keys U) y) h t := by
      apply pathEq
      intro i l v m
      have d : code T 0 x i v = code U 0 y i v := by
        rcases Nat.lt_or_eq_of_le m with u|u
        · exact e.1 _ u _
        subst v;exact e.2 _ l
      rw [rawGE (Nat.zero_le _),rawGE (Nat.zero_le _)] at d
      exact congrArg key d
    have g : gate (keys T) h x (x+t) ↔ gate (keys U) h y (y+t) := by
      rw [gateReady,gateReady];apply readyEq same
      intro i l
      have d := e.1 i l h
      rw [rawGE (Nat.zero_le _),rawGE (Nat.zero_le _)] at d
      exact congrArg key d
    by_cases u : gate (keys T) h x (x+t)
    · simp only [move,if_pos rfl,if_neg (show x+t ≠ x by omega),if_neg (show y+t ≠ y by omega),
        if_pos u,if_pos (g.mp u),eq]
      exact signOfShift _ (ox _ _) (oy _ _) (a _ _) (b _ _)
    simp [move,z,u,mt g.mpr u]
  simp [move,lo]

#print axioms entire

theorem prefixGate (q : r ∈ path R (h+1) x) (m : x ∈ path R h z)
    (_l : x < z) (a : ∀ v ∈ path R h z, x < v → v < z → R h r < R h v) :
    gate R h r z := by
  have on : r ∈ path R h x := mem_of_records q
  refine ⟨transit on m,?_⟩
  intro v u low hi
  rcases Nat.lt_or_ge x v with f|f
  · exact a _ u f hi
  exact insideRank q (comparable u m f) low

theorem gateOfGate (q : r ∈ path R (h+1) x) (m : gate R h x z) (l : x < z) :
    gate R h r z := by
  have lo : R h r ≤ R h x := by
    rcases Nat.lt_or_eq_of_le (pathLimit q) with f|f
    · exact Nat.le_of_lt (insideRank q (memLast _ _ _) f)
    exact f ▸ Nat.le_refl _
  exact prefixGate q m.1 l (fun _ u a d => Nat.lt_of_le_of_lt lo (m.2 _ u a d))

theorem isNum {a : Letter} (pos : 0 < key a) : a = num (level a) := by
  cases a <;> first | rfl | contradiction | simp [key] at pos

theorem rise (q : r ∈ path (keys T) (h+1) x) (l : r < x) :
    level (T h r) < level (T h x) ∨ keys T h r = 0 := by
  have a := insideRank q (memLast _ _ _) l
  unfold keys at *
  cases u : T h r <;> cases v : T h x <;> simp [u,v,key,level] at a ⊢ <;> omega

theorem onOrdinary (q : r ∈ path (keys T) (h+1) x) (pos : 0 < keys T h r) :
    T h x = num (level (T h x)) ∧ level (T h r) ≤ level (T h x) ∧
    move T h r s h x = num (level (T h x) - level (T h r)) := by
  rcases Nat.lt_or_eq_of_le (pathLimit q) with l|e
  · have gt := insideRank q (memLast _ _ _) l
    have b := isNum (Nat.lt_trans pos gt)
    have u := (rise q l).resolve_right (Nat.ne_of_gt pos)
    refine ⟨b,Nat.le_of_lt u,?_⟩
    have w := ((gateIff (l:=l)).mp q).1
    simp only [move,if_pos rfl,if_neg (Nat.ne_of_gt l),if_pos w]
    rw [b]
    simp [shift,level] at u ⊢
    exact u
  subst x
  exact ⟨isNum pos,Nat.le_refl _,by simp [move]⟩

theorem stamp (a : plain T) (b : stocked T s) : plain (move T h r s) ∧ stocked (move T h r s) (s+1) := by
  have oldRaw (j x) : Field.raw (move T h r s j x) ∧ old (s+1) (move T h r s j x) := by
    by_cases e : j = h
    · subst j
      have u := a h x
      have v := b h x
      unfold move;rw [if_pos rfl]
      split
      · exact ⟨trivial,trivial⟩
      split <;> cases c : T h x <;> simp [c,Field.raw,old] at u v <;> try contradiction
      all_goals try simp only [shift]
      all_goals try split
      all_goals simp [Field.raw,old] <;> omega
    have u := a j x
    have v := b j x
    simp only [move,if_neg e]
    cases c : T j x <;> simp [c,Field.raw,old] at u v ⊢ <;> omega
  exact ⟨fun j x => (oldRaw j x).1,fun j x => (oldRaw j x).2⟩

#print axioms onOrdinary

theorem inGate (q : r ∈ path (keys T) (h+1) x) (pos : 0 < keys T h r)
    (a : gate (keys T) h x z) (l : x < z) :
    keys (move T h r s) h x < keys (move T h r s) h z ↔ keys T h x < keys T h z := by
  have u := onOrdinary (s:=s) q pos
  have lt := pathLimit q
  have e : move T h r s h z = shift s (level (T h r)) (T h z) := by
    simp [move,gateOfGate q a l,show z ≠ r by omega]
  unfold keys
  rw [e,u.2.2]
  conv => rhs; lhs; rw [u.1]
  have le := u.2.1
  cases T h z with
  | num n =>
    by_cases d : n ≤ level (T h r) <;> simp [shift,key,d] <;> omega
  | _ => simp [shift,key]

theorem localGate (q : r ∈ path (keys T) (h+1) x) (pos : 0 < keys T h r) :
    gate (keys (move T h r s)) h x z ↔ gate (keys T) h x z := by
  induction z using Nat.strongRecOn with
  | ind z ih =>
    constructor
    · intro e
      have m := e.1
      rw [moveKept (Nat.le_refl _)] at m
      refine ⟨m,?_⟩
      intro v b l lt
      rw [← moveKept (T:=T) (r:=r) (s:=s) (h:=h) (Nat.le_refl _)] at b
      have d := (gateIff (l:=l)).mp (gateAlong e b (Nat.le_of_lt l) lt)
      exact (inGate q pos ((ih _ lt).mp d.1) l).mp d.2
    intro e
    unfold gate
    rw [moveKept (Nat.le_refl _)]
    refine ⟨e.1,?_⟩
    intro v b l lt
    have d := (gateIff (l:=l)).mp (gateAlong e b (Nat.le_of_lt l) lt)
    exact (inGate q pos d.1 l).mpr d.2

theorem keepActive (q : r ∈ path (keys T) (h+1) x) (pos : 0 < keys T h r) :
    x ∈ path (keys (move T h r s)) (h+1) z ↔ x ∈ path (keys T) (h+1) z := by
  rcases Nat.lt_trichotomy x z with l|e|l
  · rw [gateIff (l:=l),gateIff (l:=l),localGate q pos]
    exact and_congr_right (fun a => inGate q pos a l)
  · subst z;simp [memLast]
  exact iff_of_false (fun m => Nat.not_le_of_lt l (pathLimit m))
    (fun m => Nat.not_le_of_lt l (pathLimit m))

#print axioms keepActive

theorem sameGateOfPath (row : R j = S j) (on : x ∈ path R j z ↔ x ∈ path S j z)
    (above : x ∈ path S j z → ∀ v, x < v → (v ∈ path R j z ↔ v ∈ path S j z)) :
    gate R j x z ↔ gate S j x z := by
  unfold gate
  rw [on,row]
  apply and_congr_right
  intro ix
  constructor
  · exact fun e v u l a => e v ((above ix v l).mpr u) l a
  exact fun e v u l a => e v ((above ix v l).mp u) l a

theorem keepAll (pos : 0 < keys T h r) (hi : h < j)
    (q : r ∈ path (keys T) (h+1) x) :
    (x ∈ path (keys (move T h r s)) j z ↔ x ∈ path (keys T) j z) ∧
    (gate (keys (move T h r s)) j x z ↔ gate (keys T) j x z) := by
  induction j generalizing x with
  | zero => omega
  | succ j ih =>
    have localEq (x) (q : r ∈ path (keys T) (h+1) x) :
        x ∈ path (keys (move T h r s)) (j+1) z ↔ x ∈ path (keys T) (j+1) z := by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with d|d
      · rcases Nat.lt_trichotomy x z with l|e|l
        · rw [gateIff (l:=l),gateIff (l:=l),(ih d q).2]
          simp [keys,move,Nat.ne_of_gt d]
        · subst z;simp [memLast]
        exact iff_of_false (fun m => Nat.not_le_of_lt l (pathLimit m))
          (fun m => Nat.not_le_of_lt l (pathLimit m))
      subst j;exact keepActive q pos
    refine ⟨localEq x q,sameGateOfPath (by funext v;simp [keys,move,Nat.ne_of_gt hi]) (localEq x q) ?_⟩
    intro g v l
    have pre := priorRows g hi
    have act := transit q pre
    have qr := (keepActive (s:=s) (memLast _ _ _) pos).mpr act
    have both : v ∈ path (keys (move T h r s)) (j+1) z ∨ v ∈ path (keys T) (j+1) z →
        r ∈ path (keys T) (h+1) v := by
      intro d
      have le := Nat.le_trans (pathLimit q) (Nat.le_of_lt l)
      rcases d with a|a
      · exact (keepActive (s:=s) (memLast _ _ _) pos).mp (comparable qr (priorRows a hi) le)
      exact comparable act (priorRows a hi) le
    exact ⟨fun d => (localEq v (both (.inl d))).mp d,fun d => (localEq v (both (.inr d))).mpr d⟩

theorem higherCode (pos : 0 < keys T h r) (hi : h < j) (q : r ∈ path (keys T) (h+1) x) :
    code (move T h r s) k x j t = code T k x j t := by
  have eq := (keepAll (s:=s) (z:=x+t) pos hi q).2
  unfold code
  by_cases g : gate (keys T) j x (x+t)
  · simp [eq.mpr g,g,move,Nat.ne_of_gt hi]
  simp [mt eq.mp g,g,move,Nat.ne_of_gt hi]

#print axioms higherCode

end IHMS2.Marked
