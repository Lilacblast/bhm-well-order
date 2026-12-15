import IHMS2.SupplyBook

namespace IHMS2.Supply

abbrev Window := List Stamp
def Ev (P : Window → Prop) := ∃ v : Window, ∀ u, v ⊆ u → P u

namespace Ev

variable {P Q R : Window → Prop}

theorem of (p : ∀ u, P u) : Ev P := ⟨[],fun u _ => p u⟩

theorem get (p : Ev P) : ∃ u, P u := by
  obtain ⟨v,h⟩ := p
  exact ⟨v,h v (fun _ a => a)⟩

theorem fixed {A : Prop} (p : Ev fun _ => A) : A := p.get.choose_spec

theorem mono (p : Ev P) (f : ∀ u, P u → Q u) : Ev Q := by
  obtain ⟨v,h⟩ := p
  exact ⟨v,fun u a => f u (h u a)⟩

theorem both (p : Ev P) (q : Ev Q) : Ev (fun u => P u ∧ Q u) := by
  obtain ⟨v,h⟩ := p
  obtain ⟨w,g⟩ := q
  exact ⟨v++w,fun u m => ⟨h u (fun _ a => m (List.mem_append_left _ a)),
    g u (fun _ a => m (List.mem_append_right _ a))⟩⟩

theorem combine (p : Ev P) (q : Ev Q) (f : ∀ u, P u → Q u → R u) : Ev R :=
  (p.both q).mono fun u h => f u h.1 h.2

theorem finite {X : Type} (l : List X) (A : X → Window → Prop)
    (p : ∀ x ∈ l, Ev (A x)) : Ev (fun u => ∀ x ∈ l, A x u) := by
  induction l with
  | nil => exact Ev.of fun _ _ e => False.elim (List.not_mem_nil e)
  | cons x l ih =>
    apply (p x List.mem_cons_self).combine
      (ih (fun y e => p y (List.mem_cons_of_mem _ e)))
    intro u a b y m
    rcases List.mem_cons.mp m with rfl|h
    · exact a
    exact b y h

theorem see (s : Stamp) : Ev fun u => s ∈ u :=
  ⟨[s],fun _ h => h List.mem_cons_self⟩

end Ev

noncomputable def count (p : Stamp → Prop) (u : Window) := by
  classical
  exact (u.filter (fun x => decide (p x))).length

theorem addCount (p : Stamp → Prop) (x : Stamp) (u : Window) :
    count p (x::u) = count p u + @ite Nat (p x) (Classical.propDecidable _) 1 0 := by
  by_cases a : p x <;> simp [count,List.filter_cons,a]

theorem countLe {p q : Stamp → Prop} (sub : ∀ x, p x → q x)
    (u : Window) : count p u ≤ count q u := by
  induction u with
  | nil => exact Nat.le_refl _
  | cons x u ih =>
    rw [addCount,addCount]
    split <;> split <;> first | omega | solve_by_elim

theorem countLt {p q : Stamp → Prop} (sub : ∀ x, p x → q x)
    {u : Window} {s} (m : s ∈ u) (l : ¬p s) (r : q s) :
    count p u < count q u := by
  induction u with
  | nil => contradiction
  | cons x u ih =>
    rw [addCount,addCount]
    rcases List.mem_cons.mp m with e|e
    · subst x;rw [if_neg l,if_pos r]
      have := countLe sub u;omega
    have := ih e
    split <;> split <;> first | omega | solve_by_elim

noncomputable def pos (u : Window) (s : Stamp) := count (fun x => earlier x s) u
noncomputable def floor (u : Window) (a : Rank) := count (fun x => before x.1 a) u

theorem posLt {s t : Stamp} {u} (m : s ∈ u) (l : earlier s t) :
    pos u s < pos u t :=
  countLt (fun _ d => stampTrans d l) m (stampStrict _) l

theorem posIff {s t : Stamp} {u} (m : s ∈ u) (n : t ∈ u) :
    pos u s < pos u t ↔ earlier s t := by
  refine ⟨?_,posLt m⟩
  intro a
  rcases stampTotal s t with rfl|d|d
  · exact False.elim (Nat.lt_irrefl _ a)
  · exact d
  exact False.elim (Nat.lt_asymm a (posLt n d))

theorem posEq {s t : Stamp} {u} (m : s ∈ u) (n : t ∈ u) :
    pos u s = pos u t ↔ s = t := by
  refine ⟨?_,fun h => congrArg _ h⟩
  intro a
  rcases stampTotal s t with e|d|d
  · exact e
  · exact False.elim (Nat.ne_of_lt (posLt m d) a)
  exact False.elim (Nat.ne_of_gt (posLt n d) a)

#print axioms posIff
def pre (x y : Rank) := x = y ∨ before x y

namespace pre

variable {x y z : Rank}

theorem refl (x : Rank) : pre x x := .inl rfl

theorem split (x y : Rank) : pre x y ∨ before y x := by
  rcases order.full (total x.val) (total y.val) with e|e|e
  · exact .inl (.inl (Subtype.ext e))
  · exact .inl (.inr e)
  exact .inr e

theorem incoming (d : pre y z) (b : before x y) : before x z := by
  rcases d with rfl|g
  · exact b
  exact order.trans b g

theorem outgoing (d : pre x y) (b : before y z) : before x z := by
  rcases d with rfl|g
  · exact b
  exact order.trans g b

theorem trans (a : pre x y) (b : pre y z) : pre x z := by
  rcases a with rfl|e
  · exact b
  exact .inr (b.incoming e)

theorem le (a : pre x y) (u : Window) : floor u x ≤ floor u y :=
  countLe (fun _ b => a.incoming b) _

theorem low {s : Stamp} (a : pre x s.1) (u : Window) : floor u x ≤ pos u s :=
  countLe (fun _ b => .inl (a.incoming b)) _

end pre

theorem posLow {u : Window} {s : Stamp} {a : Rank} (m : s ∈ u)
    (d : before s.1 a) : pos u s < floor u a := by
  apply countLt (p:=fun t => earlier t s) (q:=fun t => before t.1 a) _ m (stampStrict s) d
  rintro x (v|⟨v,_⟩)
  · exact order.trans v d
  exact (show pre x.1 s.1 from .inl v).outgoing d

theorem posCut {u : Window} {s : Stamp} {a : Rank} (m : s ∈ u) :
    floor u a ≤ pos u s ↔ pre a s.1 := by
  refine ⟨?_,fun d => d.low u⟩
  intro k
  exact (pre.split a s.1).resolve_right (fun d => Nat.not_lt_of_le k (posLow m d))

theorem after (x : Rank) : ∃ y, before x y := by
  obtain ⟨y,g⟩ := beyond (fun _ => x)
  exact ⟨y,g 0⟩

theorem enlarge {x y : Rank} (d : before x y) :
    Ev (fun u => floor u x < floor u y) := by
  let s : Stamp := (x,fun _ => 0)
  exact (Ev.see s).mono fun u a =>
    Nat.lt_of_le_of_lt ((pre.refl x).low (s:=s) u) (posLow a d)

#print axioms posCut
#print axioms enlarge
end IHMS2.Supply
