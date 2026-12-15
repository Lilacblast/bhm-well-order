import IHMS2.WholePromotion

namespace IHMS2.Marked
open Copies Spine Field Letter

variable {R : Rows} {T : Sheet} {x y z r s h i j p k w t : Nat} {l : List Nat}

theorem Local.ends (a : Local R h x t l) (pos : 0 < t) : t ∈ l := by
  have u := memLast R h (x+t)
  rw [show path R h (x+t) = _ from a, List.mem_append] at u
  obtain ⟨i,m,e⟩ := List.mem_map.mp (u.resolve_left (fun q => by have := pathLimit q;omega))
  exact Nat.add_left_cancel e ▸ m

theorem Local.outer (a : Local R h x t l) (on : r ∈ path R (h+1) x) (p : 0 < t) :
    Marked.gate R h r (x+t) ↔ ∀ v ∈ l, v < t → R h r < R h (x+v) := by
  have u := pathLimit on
  constructor
  · intro g v m lt
    have z := (a.info m).1
    exact g.2 _ (a.member m) (by omega) (by omega)
  intro e
  apply prefixGate on a.on (by omega)
  intro v m b c
  rw [show path R h (x+t) = _ from a,List.mem_append] at m
  obtain ⟨i,d,rfl⟩ := List.mem_map.mp (m.resolve_left (fun q => Nat.not_le_of_lt b (pathLimit q)))
  exact e i d (by omega)

structure Coupled (T : Sheet) (k h x y t : Nat) (l : List Nat) : Prop where
  ax : Local (keys T) h x t l
  ay : Local (keys T) h y t l
  px : 0 < keys T h x
  py : 0 < keys T h y
  orig : plain T
  low : h < k
  same : ∀ i, i < t → code T k x h i = code T k y h i

theorem Coupled.synchronize (a : Coupled T k h x y t l) (m : i ∈ l) :
    (gate (keys T) h x (x+i) ↔ gate (keys T) h y (y+i)) ∧
    (i < t → (keys T h x < keys T h (x+i) ∧ keys T h y < keys T h (y+i)) ∨
      (keys T h (x+i) = keys T h (y+i) ∧
        (gate (keys T) h x (x+i) → keys T h (x+i) ≤ keys T h x ∧ keys T h (y+i) ≤ keys T h y))) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have g : gate (keys T) h x (x+i) ↔ gate (keys T) h y (y+i) := by
      rw [a.ax.gate m,a.ay.gate m]
      have l := (a.ax.info m).2
      constructor
      · intro e v n u
        have c := e _ n u
        rcases (ih v u n).2 (by omega) with d|d
        · exact d.2
        have b := (a.ax.gate n).mpr (fun _ r q => e _ r (Nat.lt_trans q u))
        exact False.elim (Nat.not_le_of_lt c (d.2 b).1)
      intro e v n u
      have c := e _ n u
      rcases (ih v u n).2 (by omega) with d|d
      · exact d.1
      have b := (a.ay.gate n).mpr (fun _ r q => e _ r (Nat.lt_trans q u))
      exact False.elim (Nat.not_le_of_lt c (d.2 ((ih v u n).1.mpr b)).2)
    refine ⟨g,?_⟩
    intro u
    have eq := a.same i u
    have ne := Nat.ne_of_gt (a.ax.info m).1
    by_cases d : gate (keys T) h x (x+i)
    · simp [code,a.low,ne,d,g.mp d] at eq
      rcases heldMatch a.px a.py (a.orig h (x+i)) (a.orig h (y+i)) eq with b|b
      · exact .inl ⟨b.1,b.2.1⟩
      exact .inr ⟨congrArg key b.2.2,fun _ => ⟨b.1,b.2.1⟩⟩
    simp [code,a.low,ne,d,mt g.mpr d] at eq
    exact .inr ⟨congrArg key eq,fun b => False.elim (d b)⟩

#print axioms Coupled.synchronize

theorem baseLe (u : r ∈ path R (h+1) x) : R h r ≤ R h x := by
  rcases Nat.lt_or_eq_of_le (pathLimit u) with d|d
  · exact Nat.le_of_lt (insideRank u (memLast _ _ _) d)
  subst r;exact Nat.le_refl _

theorem Coupled.outerSync (a : Coupled T k h x y t l) (p : 0 < t)
    (u : r ∈ path (keys T) (h+1) x) (v : r ∈ path (keys T) (h+1) y) :
    gate (keys T) h r (x+t) ↔ gate (keys T) h r (y+t) := by
  rw [a.ax.outer u p,a.ay.outer v p]
  constructor
  · intro f i m d
    rcases (a.synchronize m).2 d with q|q
    · exact Nat.lt_of_le_of_lt (baseLe v) q.2
    rw [← q.1];exact f _ m d
  intro f i m d
  rcases (a.synchronize m).2 d with q|q
  · exact Nat.lt_of_le_of_lt (baseLe u) q.1
  rw [q.1];exact f _ m d

theorem offGate (u : r ∈ path (keys T) (h+1) x) (pos : 0 < keys T h r)
    (p : 0 < t) (g : ¬ gate (keys T) h x (x+t)) :
    code (move T h r s) k x h t = move T h r s h (x+t) ∧
    code T k x h t = T h (x+t) := by
  simp [code,g,Nat.ne_of_gt p,mt (localGate (s:=s) u pos).mp g]

theorem atGate (u : r ∈ path (keys T) (h+1) x) (pos : 0 < keys T h r)
    (p : 0 < t) (g : gate (keys T) h x (x+t)) (lo : h < k) (orig : plain T) :
    code (move T h r s) k x h t =
      transfer s (level (T h r)) (code T k x h t) := by
  have on := onOrdinary (s:=s) u pos
  have le := pathLimit u
  have eq : move T h r s h (x+t) = shift s (level (T h r)) (T h (x+t)) := by
    simp [move,gateOfGate u g (by omega),show x+t ≠ r by omega]
  simp only [code,if_pos lo,if_neg (Nat.ne_of_gt p),if_pos g,
    if_pos ((localGate (s:=s) u pos).mpr g),on.2.2,eq]
  exact commutes s on.2.1 (orig _ _)

theorem stockedCode (b : stocked T s) : old s (code T k x j t) := by
  unfold code
  split
  · split
    · trivial
    split
    · exact relativeOld (b _ _)
    exact b _ _
  exact b _ _

theorem Outside.off (a : Outside R h x y t) (le : x ≤ y) :
    ¬ gate R h x (x+t) ∧ ¬ gate R h y (y+t) := by
  obtain ⟨pre,l,u,v,d,e⟩ := a
  have no (i) (f : x ≤ i) (c : path R h (i+t) = pre ++ lift i l) : ¬ gate R h i (i+t) := by
    intro g
    have on := g.1
    rw [c,List.mem_append] at on
    rcases on with b|b
    · exact Nat.not_le_of_lt (u _ b) f
    obtain ⟨j,m,w⟩ := List.mem_map.mp b
    have := v j m
    omega
  exact ⟨no _ (Nat.le_refl _) d,no _ le e⟩

#print axioms atGate

theorem higherSign (orig : plain T) (b : stocked T s) (pos : 0 < keys T h r)
    (u : r ∈ path (keys T) (h+1) x) (lo : h < k)
    (ax : regular T k x) (ay : regular T k y) (rel : x ∈ path (keys T) k y) :
    Exact (code (move T h r s) k x) (code (move T h r s) k y) (code T k x) (code T k y) := by
  have v := transit u (priorRows rel lo)
  intro t j q
  rcases Nat.lt_trichotomy j h with l|e|l
  · simp [moveLow l]
  · subst j
    by_cases z : t = 0
    · simp [code,lo,z]
    have p := Nat.pos_of_ne_zero z
    have le := pathLimit rel
    have l := pathLimit u
    have off (a : ¬ gate (keys T) h x (x+t)) (d : ¬ gate (keys T) h y (y+t))
        (g : gate (keys T) h r (x+t) ↔ gate (keys T) h r (y+t)) :
        Agrees (code (move T h r s) k x h t) (code (move T h r s) k y h t)
          (code T k x h t) (code T k y h t) := by
      have e := offGate (s:=s) (k:=k) u pos p a
      have f := offGate (s:=s) (k:=k) v pos p d
      rw [e.1,e.2,f.1,f.2]
      exact sameShift orig b (by omega) (by omega) g
    have eq : ∀ i, i < t → code T k x h i = code T k y h i := fun i m => q.1 _ m _
    rcases align orig (Nat.le_of_lt lo) ax ay rel (earlierRows q) with ⟨list,m,n⟩|a
    · have pair : Coupled T k h x y t list := ⟨m,n,ax _ lo,ay _ lo,orig,lo,eq⟩
      have same := (pair.synchronize (m.ends p)).1
      by_cases d : gate (keys T) h x (x+t)
      · rw [atGate u pos p d lo orig,atGate v pos p (same.mp d) lo orig]
        have left := transferLt (a:=level (T h r)) (stockedCode (k:=k) (x:=x) (j:=h) (t:=t) b)
          (stockedCode (k:=k) (x:=y) (j:=h) (t:=t) b)
        have right := transferLt (a:=level (T h r)) (stockedCode (k:=k) (x:=y) (j:=h) (t:=t) b)
          (stockedCode (k:=k) (x:=x) (j:=h) (t:=t) b)
        exact ⟨sameLetter left right,left⟩
      exact off d (mt same.mpr d) (pair.outerSync p u v)
    exact off (a.off le).1 (a.off le).2 (a.sameGate l le eq)
  simp [higherCode pos l u,higherCode pos l v]

#print axioms higherSign

end IHMS2.Marked
