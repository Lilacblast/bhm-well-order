import IHMS2.MarkedPath

namespace IHMS2.Marked
open Copies Spine Field Letter

variable {M R : Rows} {T : Sheet} {x y z r s h i j p k w t : Nat}
variable {l pre a b : List Nat}

def Together (R : Rows) (j x y t : Nat) :=
  Internal R j x y t ∨ Outside R j x y t

def EqualRow (T : Sheet) (k j x y t : Nat) :=
  ∀ i, i ≤ t → code T k x j i = code T k y j i

theorem start (R : Rows) (x y t : Nat) : Internal R 0 x y t := by
  have e (u) : Local R 0 u t ((List.range t).map (1+·)) := by
    unfold Local
    rw [path,path,Nat.add_right_comm u t 1,List.range_add]
    simp [lift,Function.comp_def,Nat.add_assoc]
  exact ⟨_,e x,e y⟩

theorem unrooted (p : ∀ u ∈ pre, u < x) (q : ∀ i ∈ l, 0 < i)
    (e : path R j (x+t) = pre ++ lift x l)
    (m : i ∈ l) : i ≤ t ∧ x ∉ path R j (x+i) := by
  have a : x+i ∈ path R j (x+t) := by
    rw [e];exact List.mem_append_right _ (liftMem m x)
  have u := pathLimit a
  refine ⟨by omega,fun b => ?_⟩
  have z := transit b a
  rw [e,List.mem_append] at z
  obtain ⟨v,d,t⟩ := List.mem_map.mp (z.resolve_left (fun f => Nat.lt_irrefl _ (p _ f)))
  have := q v d
  omega

theorem outsideRaw (no : x ∉ path (keys T) j (x+i)) (pos : 0 < i) :
    code T k x j i = T j (x+i) := by
  have a : ¬ gate (keys T) j x (x+i) := fun g => no g.1
  simp [code,Nat.ne_of_gt pos,a]

theorem Outside.later (out : Outside (keys T) j x y t) (le : x ≤ y)
    (eq : EqualRow T k j x y t) :
    Outside (keys T) (j+1) x y t := by
  obtain ⟨u,v,a,b,c,d⟩ := out
  apply Outside.step a b (congrArg _ c) (congrArg _ d)
  intro i m
  obtain ⟨l,f⟩ := unrooted a b c m
  obtain ⟨_,g⟩ := unrooted (fun _ h => Nat.lt_of_lt_of_le (a _ h) le) b d m
  have z := eq i l
  rw [outsideRaw f (b i m),outsideRaw g (b i m)] at z
  exact congrArg key z

theorem localErase (loc : Local R j x t (a ++ i::b))
    (init : path R j x = pre ++ l) (high : WeakAbove (R j) (R j (x+i)) l)
    (unbroken : Aloft R j x a) (e : R j (x+i) ≤ R j x) :
    records (R j) (path R j (x+t)) =
      records (R j) (pre ++ lift x (i::b)) := by
  have h : WeakAbove (R j) (R j (x+i)) (lift x a) := by
    intro v m
    obtain ⟨q,d,rfl⟩ := List.mem_map.mp m
    exact Nat.le_trans e (Nat.le_of_lt (unbroken q d))
  have d := weakJoin high h
  unfold Local lift at *
  rw [loc,init,List.map_append,← List.append_assoc,List.append_assoc pre l,
    List.map_cons,eraseBlock pre _ _ _ d]

#print axioms Outside.later

def Clear (R : Rows) (j x y : Nat) (l : List Nat) :=
  Aloft R j x l ∧ Aloft R j y l

theorem splitLow (R : Rows) (j x y : Nat) (l : List Nat) :
    Clear R j x y l ∨ ∃ a i b, l = a ++ i::b ∧ Clear R j x y a ∧
      (R j (x+i) ≤ R j x ∨ R j (y+i) ≤ R j y) := by
  induction l with
  | nil => exact .inl (by simp [Clear,Aloft])
  | cons z l ih =>
    by_cases bad : R j (x+z) ≤ R j x ∨ R j (y+z) ≤ R j y
    · exact .inr ⟨[],z,l,rfl,by simp [Clear,Aloft],bad⟩
    have push {u} (g : Clear R j x y u) : Clear R j x y (z::u) := by
      constructor
      · intro v m
        rcases List.mem_cons.mp m with e|e
        · subst v;omega
        exact g.1 v e
      intro v m
      rcases List.mem_cons.mp m with e|e
      · subst v;omega
      exact g.2 v e
    rcases ih with g|⟨a,i,b,e,c,d⟩
    · exact .inl (push g)
    exact .inr ⟨z::a,i,b,by rw [e];rfl,push c,d⟩

structure Compare (T : Sheet) (k j x y t : Nat) (l : List Nat) : Prop where
  raw : plain T
  low : j < k
  left : Local (keys T) j x t l
  right : Local (keys T) j y t l
  row : EqualRow T k j x y t
  baseX : 0 < keys T j x
  baseY : 0 < keys T j y

theorem Compare.test (e : Compare T k j x y t l) (m : i ∈ l)
    (prior : ∀ v ∈ l, v < i →
      keys T j x < keys T j (x+v) ∧ keys T j y < keys T j (y+v)) :
    (keys T j x < keys T j (x+i) ∧ keys T j y < keys T j (y+i) ∧
      keys T j (x+i) - keys T j x = keys T j (y+i) - keys T j y) ∨
    (keys T j (x+i) ≤ keys T j x ∧ keys T j (y+i) ≤ keys T j y ∧
      T j (x+i) = T j (y+i)) := by
  obtain ⟨pos,b⟩ := e.left.info m
  have eq := e.row i b
  have gx := (e.left.gate m).mpr (fun v p a => (prior _ p a).1)
  have gy := (e.right.gate m).mpr (fun v p a => (prior _ p a).2)
  simp only [code,if_pos e.low,if_neg (Nat.ne_of_gt pos),if_pos gx,if_pos gy] at eq
  exact heldMatch e.baseX e.baseY (e.raw _ _) (e.raw _ _) eq

theorem Compare.higher (e : Compare T k j x y t l)
    (hi : Clear (keys T) j x y l) : Internal (keys T) (j+1) x y t := by
  have offsets (i) (m : i ∈ l) :=
    ((e.test m (fun _ p _ => ⟨hi.1 _ p,hi.2 _ p⟩)).resolve_right
      (fun q => Nat.not_le_of_lt (hi.1 i m) q.1)).2.2
  have u : climb (keys T) j x l = climb (keys T) j y l := by
    apply recordsOn
    intro i a v b
    have il := offsets i a
    have vl := offsets v b
    have ix := hi.1 i a
    have iy := hi.2 i a
    have vx := hi.1 v b
    have vy := hi.2 v b
    omega
  exact ⟨_,e.left.climb hi.1,u.symm ▸ e.right.climb hi.2⟩

theorem Compare.after (e : Compare T k j x y t (a ++ i::b))
    (hi : Clear (keys T) j x y a) (first : keys T j (x+i) ≤ keys T j x ∨
      keys T j (y+i) ≤ keys T j y) :
    keys T j (x+i) ≤ keys T j x ∧ keys T j (y+i) ≤ keys T j y ∧
    Levels (keys T) j x y (i::b) := by
  have mo : i ∈ a ++ i::b := List.mem_append_right _ List.mem_cons_self
  have tail := (List.pairwise_cons.mp (List.pairwise_append.mp e.left.sorted).2.1).1
  have init (v) (m : v ∈ a ++ i::b) (f : v < i) :=
    (List.mem_append.mp m).resolve_right (fun z =>
      (List.mem_cons.mp z).elim (fun v => Nat.ne_of_lt f v) (fun b => Nat.lt_asymm f (tail _ b)))
  obtain ⟨u,w,q⟩ := (e.test mo (fun v n f =>
    ⟨hi.1 _ (init v n f),hi.2 _ (init v n f)⟩)).resolve_left
      (fun p => by have := p.1;have := p.2.1;omega)
  refine ⟨u,w,?_⟩
  intro v n
  rcases List.mem_cons.mp n with rfl|later
  · exact congrArg key q
  have m := List.mem_append_right a n
  have gx : ¬gate (keys T) j x (x+v) := fun g =>
    Nat.not_lt_of_le u ((e.left.gate m).mp g i mo (tail v later))
  have gy : ¬gate (keys T) j y (y+v) := fun g =>
    Nat.not_lt_of_le w ((e.right.gate m).mp g i mo (tail v later))
  obtain ⟨pos,d⟩ := e.left.info m
  have eq := e.row _ d
  simp only [code,if_pos e.low,if_neg (Nat.ne_of_gt pos),if_neg gx,if_neg gy] at eq
  exact congrArg key eq

#print axioms Compare.higher
#print axioms Compare.after

theorem Compare.coalesce (e : Compare T k j x y t (a ++ i::b))
    (rel : x ∈ path (keys T) (j+1) y)
    (hi : Clear (keys T) j x y a)
    (first : keys T j (x+i) ≤ keys T j x ∨ keys T j (y+i) ≤ keys T j y) :
    Outside (keys T) (j+1) x y t := by
  obtain ⟨u,v,eq⟩ := e.after hi first
  obtain ⟨more,g⟩ := before (j:=j) (R:=keys T) (mem_of_records rel)
  have xeq := pathEnd (keys T) j x
  rw [xeq,List.append_assoc,List.singleton_append] at g
  have ax : WeakAbove (keys T j) (keys T j (x+i)) [x] := by
    intro z m;rw [List.mem_singleton.mp m];exact u
  have ay : WeakAbove (keys T j) (keys T j (y+i)) (x::more) := by
    have f := eq i List.mem_cons_self
    rw [← f]
    intro z m
    rcases List.mem_cons.mp m with rfl|h
    · exact u
    have pw := ordered (keys T) j y
    rw [g,List.pairwise_append,List.pairwise_cons] at pw
    have q := pw.2.1.1 _ h
    have m : z ∈ path (keys T) j y := by
      rw [g];exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
    exact Nat.le_trans u (Nat.le_of_lt (insideRank rel m q))
  exact Outside.step (fun _ m => (pastMem.mp m).2)
    (fun _ m => (e.left.info (List.mem_append_right _ m)).1)
    (localErase e.left xeq ax hi.1 u) (localErase e.right g ay hi.2 v) eq

theorem compareRow (orig : plain T) (low : j < k)
    (ax : regular T k x) (ay : regular T k y)
    (rel : x ∈ path (keys T) k y)
    (eq : EqualRow T k j x y t) (u : Together (keys T) j x y t) :
    Together (keys T) (j+1) x y t := by
  rcases u with ⟨l,a,b⟩|d
  · have e : Compare T k j x y t l := ⟨orig,low,a,b,eq,ax j low,ay j low⟩
    rcases splitLow (keys T) j x y l with g|⟨v,i,w,rfl,h,f⟩
    · exact .inl (e.higher g)
    exact .inr (e.coalesce (priorRows rel low) h f)
  exact .inr (d.later (pathLimit rel) eq)

theorem align (orig : plain T) (le : h ≤ k)
    (ax : regular T k x) (ay : regular T k y)
    (rel : x ∈ path (keys T) k y)
    (eq : ∀ j, j < h → EqualRow T k j x y t) : Together (keys T) h x y t := by
  induction h with
  | zero => exact .inl (start _ _ _ _)
  | succ j ih =>
    exact compareRow orig le ax ay rel (eq j (Nat.lt_succ_self _))
      (ih (by omega) (fun i l => eq _ (Nat.lt_succ_of_lt l)))

theorem onExit {u} (le : x ≤ y) (a : u ≤ x) (b : Outside R j x y t) :
    u ∈ path R j (x+t) ↔ u ∈ path R j (y+t) := by
  obtain ⟨pre,l,_,pos,m,n⟩ := b
  have out (z) (lz : u ≤ z) : u ∉ lift z l := by
    intro h
    obtain ⟨i,p,e⟩ := List.mem_map.mp h
    have := pos _ p;omega
  rw [m,n,List.mem_append,List.mem_append,or_iff_left (out _ a),
    or_iff_left (out _ (Nat.le_trans a le))]

#print axioms align
#print axioms onExit

end IHMS2.Marked
