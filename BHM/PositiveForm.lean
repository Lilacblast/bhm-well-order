import BHM.SourceLaw

namespace IHMS2.Marked
open Copies Spine Field Letter Link

variable {E : Layout} {R : Rows} {T U : Sheet} {x y z r s h i j v k w t n m a b p : Nat}

/-- Activity tests only follow the physical parent chain. An ordinary
zero below a previous exit on that same chain is unrestricted. -/
structure Positive (E : Layout) (T : Sheet) (h r : Nat) : Prop where
  base : Zeroed T h r
  interior : ∀ j, j < h → ∀ x, r < x → x < r + E.len r →
    gate (keys T) j r x → T j x ≠ num 0

theorem gateBelow (lo : i < h) :
    gate (keys (move T h r s)) i w z ↔ gate (keys T) i w z := by
  simp only [gate,moveKept (Nat.le_of_lt lo)]
  simp [keys,move,Nat.ne_of_lt lo]

theorem gateAtRoot (pos : 0 < keys T h r) :
    gate (keys (move T h r s)) h r z ↔ gate (keys T) h r z :=
  localGate (memLast _ _ _) pos

theorem shiftPositive (x : Letter) (s b) : shift s b x ≠ num 0 := by
  cases x with
  | num n =>
    by_cases l : n ≤ b <;> simp [shift,l] <;> omega
  | _ => simp [shift]

theorem Positive.next (u : Positive E T h r) (pos : 0 < keys T h r) :
    Positive E (move T h r s) (h+1) r := by
  constructor
  · intro j l
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with e|e
    · simp [move,Nat.ne_of_lt e,u.base j e]
    subst j;simp [move]
  intro j l x p q g
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with e|e
  · simp [move,Nat.ne_of_lt e,u.interior j e x p q ((gateBelow e).mp g)]
  subst j
  have d := (gateAtRoot pos).mp g
  simp only [move,if_pos rfl,if_neg (Nat.ne_of_gt p),if_pos d]
  exact shiftPositive _ _ _

theorem Positive.recover (u : Positive E T h r) (d : t < E.len r) (j : Nat) :
    code T h r j t = T j (r+t) := by
  rcases Nat.lt_or_ge j h with e|e
  · by_cases z : t = 0
    · subst t;simp [code,e,u.base j e]
    by_cases g : gate (keys T) j r (r+t)
    · have no := u.interior j e (r+t) (by omega) (by omega) g
      simp only [code,if_pos e,if_neg z,if_pos g,u.base j e]
      cases q : T j (r+t) <;> simp [q,level,relative] at no ⊢
      simp [no]
    simp [code,e,z,g]
  exact rawGE e

noncomputable def body (E : Layout) (T : Sheet) (r : Nat) := ribbon (code T 0 r) E.m (E.len r)

theorem sameRun {f g : Nat → Letter}
    (q : ∀ u, p ≤ u → u < p+n → f u = g u) : run f p n = run g p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [run,run,q _ (by omega) (by omega),ih (fun _ _ _ => q _ (by omega) (by omega))]

theorem Positive.full (u : Positive E T h r) (pos : 0 < E.m) :
    (view E T).cone h r = body E T r := by
  apply sameRun
  intro j _ l
  have d := (Nat.div_lt_iff_lt_mul pos).mpr (show j < E.len r * E.m by simpa using l)
  unfold strand
  rw [u.recover d,rawGE (Nat.zero_le _)]

theorem runMem {f : Nat → Letter} {c : Letter} (g : c ∈ run f p n) :
    ∃ u, p ≤ u ∧ u < p+n ∧ c = f u := by
  induction n generalizing p with
  | zero => contradiction
  | succ n ih =>
    rw [run] at g
    rcases List.mem_cons.mp g with e|e
    · exact ⟨p,by omega,by omega,e⟩
    obtain ⟨u,b,d,m⟩ := ih e
    exact ⟨u,by omega,by omega,m⟩

theorem bodyRaw (q : plain T) : ∀ c ∈ body E T r, Field.raw c := by
  intro c p
  obtain ⟨u,_,_,rfl⟩ := runMem p
  unfold strand
  rw [rawGE (Nat.zero_le _)]
  exact q _ _

#print axioms Positive.full

theorem rawClip {l : List Letter} (p : ∀ c ∈ l, Field.raw c) :
    clip Field.base i l = l := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih =>
    have u := p _ List.mem_cons_self
    have next := ih (i:=i+1) (fun c m => p c (List.mem_cons_of_mem _ m))
    cases a <;> simp [clip,hit,Field.base,Field.raw,next] at u ⊢

theorem Positive.shortEq (u : Positive E T h r) (pos : 0 < E.m) (q : plain T) :
    short (view E T) h r = body E T r := by
  unfold short;rw [u.full pos,rawClip (bodyRaw q)]

theorem rootRestore (f : Rel E.m h s (tree E T) (tree E U) r)
    (p : Positive E U h r) (q : plain U) (pos : 0 < E.m) (l : h ≤ E.m) :
    cut E.m h s (body E U r) = short (view E T) h r := by
  have a := onTree.mp f.root
  have e := (relLevel f l a).restore a
  rwa [p.shortEq pos q] at e

theorem bodyEmbedding {E' : Layout} (b : stocked T s) (c : stocked U s)
    (orig : plain T) (dest : plain U) (q : blank T E.m) (v : blank U E.m)
    (l : h < E.m) (m : E'.m = E.m) (eq : T h x = U h y) :
    Lex (body E (move T h x s) x) (body E' (move U h y s) y) ↔
      Lex (body E T x) (body E' U y) := by
  unfold body
  rw [m]
  exact (ribbonPair (by omega : 0 < E.m)
    ((q.moveBlank l).pad (Nat.zero_le _)) ((v.moveBlank l).pad (Nat.zero_le _))
    (q.pad (Nat.zero_le _)) (v.pad (Nat.zero_le _)) (entire orig dest b c eq) _ _).1

theorem startRel (p : support E T 1 r r)
    (a : plain T) (old : stocked T s) (q : blank T E.m) :
    Positive E (move T 0 r s) 1 r ∧ Rel E.m 1 s (tree E T) (tree E (move T 0 r s)) r := by
  have pos : Positive E T 0 r := ⟨fun _ b => False.elim (by omega),fun _ b => False.elim (by omega)⟩
  exact ⟨pos.next (p.1 0 (by omega)),raiseRel a old q pos.base p⟩

theorem startDepth (p : support E T 1 r r)
    (q : ∀ x, r < x → x < r + E.len r → keys T 0 r < keys T 0 x)
    (lo : r ≤ x) (hi : x < r + E.len r) :
    move T 0 r s 0 x = num (level (T 0 x) - level (T 0 r)) := by
  have m : r ∈ path (keys T) 1 x := by
    apply keepRoot (j:=0)
    · simp [path];omega
    intro v u a;have := pathLimit u;exact q _ a (by omega)
  exact (onOrdinary m (p.1 0 (by omega))).2.2

#print axioms bodyEmbedding
#print axioms rootRestore
#print axioms startDepth

end IHMS2.Marked
