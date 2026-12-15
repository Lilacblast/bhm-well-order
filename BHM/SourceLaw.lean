import BHM.RowLaw

namespace IHMS2.Marked
open Copies Spine Field Letter Link

variable {E : Layout} {R : Rows} {T U : Sheet} {x y z r s h i j v k w t n m a b p : Nat}
  {A B : Nat → Prop}

theorem Edge.pastEq (u : Edge R k x y) : past R k y = path R k x := by
  obtain ⟨l,d⟩ := pastPair (pastMem.mpr ⟨u.1,u.2.1⟩)
  have e : l = [] := by
    cases l with
    | nil => rfl
    | cons v t =>
      have q : v ∈ past R k y := by rw [d];simp
      have a := ordered R k y
      rw [pathEnd R k y,d,List.pairwise_append,List.pairwise_append] at a
      have b := a.1.2.2 x (memLast _ _ _) v List.mem_cons_self
      have g := pastMem.mp q
      have : v = x := u.2.2 v ⟨g.1,Nat.le_of_lt b⟩ g.2
      omega
  simpa [e] using d

theorem Edge.edgeRise (u : Edge R k x y) (f : R k x < R k y) :
    Edge R (k+1) x y := by
  refine ⟨keepRoot u.1 ?_,u.2.1,fun v h l => u.2.2 v ⟨mem_of_records h.1,h.2⟩ l⟩
  intro v q l
  rcases Nat.lt_or_eq_of_le (pathLimit q) with b|b
  · exact False.elim (Nat.ne_of_gt l (u.2.2 v ⟨q,Nat.le_of_lt l⟩ b))
  subst v;exact f

theorem Edge.dadEq (u : Edge R (k+1) x y) : dad R k y = some x := by
  change (past R _ _).getLast? = _
  rw [u.pastEq,pathEnd R (k+1) x];simp

theorem Edge.bound (u : Edge R k x y) (c : Canonical R k y) : R k y ≤ R k x + 1 := by
  rcases Nat.lt_or_ge (R k x) (R k y) with l|l
  · have e := c y (Nat.le_refl _)
    rw [(u.edgeRise l).dadEq] at e
    exact Nat.le_of_eq e
  omega

theorem decodeEdge :
    Edge (keys (encode R)) k x y ↔ Edge R k x y := by
  simp only [Edge,segment,encodePath]

theorem decodeLevel :
    SameLevel (keys (encode R)) k x y ↔ SameLevel R k x y := by
  simp only [SameLevel,encodePath]
  simp [keys,encode,key]

theorem decodeCone (q : blank (encode R) E.m) (l : k ≤ E.m) (pos : 0 < E.m) :
    coneLess E (encode R) k x y ↔ ConeLT R k E.len x y := by
  unfold coneLess view
  rw [ribbonOrder pos (q.pad l) (q.pad l),actualCode,actualCode]
  rfl

#print axioms decodeCone

/-- A BHM certificate after inserting the address row.  The continuation
is the entire remaining suffix at every column. -/
structure BSource (M : Rows) (w : Nat) (b : Nat → Nat) : Prop where
  sizes : Lengths M w b
  base : ∀ x, x < w → M 0 x = x
  canon : ∀ y, y < w → ∀ j, Canonical M j y
  range : ∀ k, 0 < k → ∀ x v y, x < v → v < y → y < w →
    SameLevel M k x v →
    (∀ z, segment M k x v z → x < z → z < v → ¬SameLevel M k x z) →
    SameLevel M k v y →
    (∀ z, segment M k v y z → z < y → SameLevel M k x z → ¬ConeLT M k b z x) →
    ConeLT M k b y v

theorem sourceLaw (data : BSource R E.n E.len) (q : blank (encode R) E.m)
    (ph : 0 < k) (hi : k ≤ E.m) :
    Law E (encode R) k (fun p => p < E.n) := by
  have pos := Nat.lt_of_lt_of_le ph hi
  constructor
  · intro x y _ b u
    have f := (decodeEdge.mp u).bound (data.canon y b k)
    simp [keys,encode,key];omega
  intro x v y _ _ f u d l floor
  rw [decodeCone q hi pos]
  refine data.range k ph x v y u.2.1 l f (decodeLevel.mp u.1.1) ?_ (decodeLevel.mp d.1) ?_
  · intro z t b c m
    exact u.2.2 _ ⟨by rw [encodePath];exact t.1,t.2⟩ b c ⟨decodeLevel.mpr m⟩
  intro z s b m
  exact mt (decodeCone q hi pos).mpr (floor _ ⟨by rw [encodePath];exact s.1,s.2⟩ b ⟨decodeLevel.mpr m⟩)

theorem sourceProjection (data : BSource R E.n E.len) (q : blank (encode R) E.m)
    (ph : 0 < k) (hi : k ≤ E.m)
    (rel : Rel E.m k s (tree E (encode R)) (tree E T) r) :
    Law E T k (support E T k r) := by
  have eq : support E (encode R) k r = support E T k r :=
    (relLevel rel hi (onTree.mp rel.root)).supp
  rw [← eq]
  exact (relCarry rel hi).transmit ((sourceLaw data q ph hi).small (fun _ p => p.2.2))

#print axioms sourceProjection

end IHMS2.Marked
