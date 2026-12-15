import BHM.Upward

namespace IHMS2.Real
open Supply Marked Copies Link Cell

variable {P Q R : Site} {T : Canvas} {x y z w h i k j m n : Nat} {a b : Rank} {A : Group}

structure Piece (m d : Nat) (P : Site) : Prop where
  start : Start P
  width : P.E.m = m
  depth : P.T 0 P.r = num d

variable {d : Nat} {s : Stamp}

theorem Start.width (p : Start P) : 0 < P.E.m := by
  obtain ⟨_,_,_,_,m,_⟩ := p.get;exact m

theorem Start.mass (p : Start P) : 0 < P.E.len P.r := by
  obtain ⟨_,_,_,_,_,t,_,f⟩ := p.get;exact f.mass t

theorem Start.tall (p : Start P) (e : P.T 0 P.r = num d)
    (a : P.r < x) (b : x < P.r + P.E.len P.r) : d+1 < cols P.T 0 x := by
  obtain ⟨u,_,_,_,_,t,_,f⟩ := p.get
  have v := ((f.tree t x).mpr ⟨Nat.le_of_lt a,b⟩).2.1
  rw [keyPaint] at v
  have z := insideRank v (memLast ..) a
  have l : cols P.T 0 P.r = d+1 := by simp [cols,e]
  rw [l] at z;exact z

theorem spanHead {n m : Nat} (a : 0 < n) (b : 0 < m) (T i) :
    ∃ l, span T m i n = T 0 i :: l := by
  unfold span
  obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.mul_pos a b))
  rw [e,line]
  simp

theorem Piece.head (p : Piece m d P) : ∃ l, value P = num d :: l := by
  rw [rawValue,← p.depth];exact spanHead p.start.mass p.start.width _ _

theorem Piece.extends (p : Piece m d P) (q : Piece m d Q)
    {v : Text} (eq : value Q = value P ++ v) (ne : v ≠ []) :
    ∃ j l, d < j ∧ v = num j :: l := by
  have w := p.width.trans q.width.symm
  have e := congrArg List.length eq
  rw [List.length_append,valueSize,valueSize,w] at e
  have nonzero : 0 < v.length := List.length_pos_iff.mpr ne
  have lt : P.E.len P.r < Q.E.len Q.r := by
    apply Nat.lt_of_not_ge;intro le
    have u := Nat.mul_le_mul_right Q.E.m le
    omega
  obtain ⟨k,hi,a⟩ : ∃ k, 0 < k ∧ Q.E.len Q.r = P.E.len P.r + k :=
    ⟨Q.E.len Q.r-P.E.len P.r,by omega,by omega⟩
  have g := q.start.tall q.depth (Nat.lt_add_of_pos_right p.start.mass)
    (Nat.add_lt_add_left lt Q.r)
  obtain ⟨j,c⟩ := byNumber (Nat.lt_trans (Nat.succ_pos _) g)
  have l : d < j := by simp [cols,c] at g;omega
  rw [rawValue,rawValue,w,a,spanAdd q.start.width] at eq
  have len : (span Q.T Q.E.m Q.r (P.E.len P.r)).length =
      (span P.T Q.E.m P.r (P.E.len P.r)).length := by simp [span]
  have t := congrArg (List.drop (span P.T Q.E.m P.r (P.E.len P.r)).length) eq
  rw [← len,List.drop_left,len,List.drop_left] at t
  obtain ⟨r,e⟩ := spanHead hi q.start.width Q.T (Q.r + P.E.len P.r)
  exact ⟨j,r,l,t.symm.trans (e.trans (by rw [c]))⟩

theorem lexSplit {l r : Text} (le : side.lt l r) :
    (∀ s t, side.lt (l++s) (r++t)) ∨ ∃ u, r = l++u ∧ u ≠ [] := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => exact False.elim le
    | cons y r => exact .inr ⟨_,rfl,List.cons_ne_nil _ _⟩
  | cons x l ih =>
    cases r with
    | nil => exact False.elim le
    | cons y r =>
      rcases le with t|⟨e,g⟩
      · exact .inl fun _ _ => .inl t
      subst y
      rcases ih g with a|⟨u,eq,v⟩
      · exact .inl fun s t => .inr ⟨rfl,a s t⟩
      exact .inr ⟨u,by rw [eq];rfl,v⟩

noncomputable def stack : List Site → Text
  | [] => []
  | P::ps => value P ++ stack ps

def Pieces (m d : Nat) (ps : List Site) := ∀ P ∈ ps, Piece m d P

theorem Piece.next {xs : List Site} (p : Piece m d P) (q : Piece m d Q)
    (s : Pieces m d xs) (le : side.lt (value P) (value Q)) (t : Text) :
    side.lt (value P ++ stack xs) (value Q ++ t) := by
  rcases lexSplit le with g|⟨u,eq,ne⟩
  · exact g _ _
  obtain ⟨j,l,lt,c⟩ := p.extends q eq ne
  rw [eq,List.append_assoc,appendStrict,c,List.cons_append]
  cases xs with
  | nil => exact trivial
  | cons R rs =>
    obtain ⟨k,b⟩ := (s R List.mem_cons_self).head
    rw [stack,b,List.cons_append];exact .inl lt

#print axioms Piece.next

variable {xs ys : List Site}

theorem Pieces.tail (a : Pieces m d (P::xs)) : Pieces m d xs :=
  fun _ e => a _ (List.mem_cons_of_mem _ e)

theorem stackLe (p : Pieces m d xs) (q : Pieces m d ys)
    (v : Seq.WeakWord orderSite xs ys) : side.le (stack xs) (stack ys) := by
  induction xs generalizing ys with
  | nil =>
    cases eq : stack ys with
    | nil => exact .inl rfl
    | cons => exact .inr trivial
  | cons P xs ih =>
    obtain ⟨l,w⟩ := v 0 (by simp)
    cases ys with
    | nil => simp at l
    | cons Q ys =>
      have u : orderSite P Q := w
      rw [stack,stack]
      rcases u with e|t
      · have s : Seq.WeakWord orderSite xs ys := by
          intro i hi
          obtain ⟨k,b⟩ := v (i+1) (by simp [hi])
          exact ⟨by simpa using k,by simpa using b⟩
        rw [e]
        rcases ih p.tail q.tail s with r|r
        · exact .inl (by rw [r])
        exact .inr ((appendStrict _ _ _).mpr r)
      exact .inr ((p _ List.mem_cons_self).next (q _ List.mem_cons_self) p.tail t _)

structure First (a : Rank) (s : Stamp) (b : Rank) : Prop where
  stamp : ∀ u, pos u s = floor u a
  next : Supply.before a b

theorem firstAbove (f : Nat → Rank) :
    ∃ a s b, First a s b ∧ ∀ i, pre (f i) a := by
  obtain ⟨u,e⟩ := beyond f
  obtain ⟨v,t⟩ := bottomStamp u
  obtain ⟨w,k⟩ := after u
  exact ⟨u,v,w,⟨t,k⟩,fun i => .inr (e i)⟩

def Admitted (m d : Nat) (a : Rank) (P : Site) := Piece m d P ∧ pre P.a a

noncomputable def firstTree (s : Stamp) (b : Rank) (P : Site) := P.lift 0 s b

theorem First.draw (f : First a s b) (g : Admitted m d a P) :
    Draw 1 P (firstTree s b P) :=
  let z := g.1.start.oneLift g.2 f.stamp f.next
  ⟨z.1,a,z.2⟩

theorem First.le (f : First a s b) (p : Admitted m d a P) (q : Admitted m d a Q) :
    ord (firstTree s b P) (firstTree s b Q) ↔ orderSite P Q := by
  rw [((f.draw p).1.geo.ordEq (f.draw q).1.geo)]
  obtain ⟨u,⟨⟨g,k,pad,_,_⟩,j,l,v,pos,_⟩,e,r⟩ :=
    ((p.1.start.both q.1.start).both
      ((reading (value (firstTree s b Q)) (value (firstTree s b P))).both
        (reading (value Q) (value P)))).get
  apply reverseLt
  rw [← e.1,← r.1,paintValue,paintValue,paintValue,paintValue]
  have w := p.1.width.trans q.1.width.symm
  simp only [firstTree,Site.lift,paintAdvance,f.stamp]
  exact bodyEmbedding (l.higher (q.2.le u)) (k.higher (p.2.le u)) j g v (w ▸ pad) pos w
    (by simp [paint,p.1.depth,q.1.depth])

def Batch (m d : Nat) (a : Rank) (xs : List Site) := ∀ P ∈ xs, Admitted m d a P

theorem First.sorted (f : First a s b) (p : Batch m d a xs)
    (v : Seq.Nonincreasing orderSite xs) :
    Seq.Nonincreasing ord (xs.map (firstTree s b)) := by
  intro i j l hi hj
  have t : i < xs.length := by simpa using hi
  have g : j < xs.length := by simpa using hj
  rw [List.getElem_map,List.getElem_map]
  exact (f.le (p _ (List.getElem_mem g)) (p _ (List.getElem_mem t))).mpr (v i j l t g)

theorem First.reflect (f : First a s b) (p : Batch m d a xs) (q : Batch m d a ys)
    (v : Seq.WeakWord ord (xs.map (firstTree s b)) (ys.map (firstTree s b))) :
    side.le (stack xs) (stack ys) := by
  apply stackLe (m:=m) (d:=d) (fun _ e => (p _ e).1) (fun _ e => (q _ e).1)
  intro i hi
  obtain ⟨l,r⟩ := v i (by simpa using hi)
  have u : i < ys.length := by simpa using l
  rw [List.getElem_map,List.getElem_map] at r
  exact ⟨u,(f.le (p _ (List.getElem_mem hi)) (q _ (List.getElem_mem u))).mp r⟩

#print axioms First.reflect
#print axioms First.sorted
end IHMS2.Real
