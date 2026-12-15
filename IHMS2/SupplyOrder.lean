import IHMS2.SelectiveGap

namespace IHMS2.Supply

universe u
variable {X : Type u}

structure Segment (X : Type u) where
  has : X → Prop
  lt : X → X → Prop
  live : ∀ ⦃x y⦄, lt x y → has x ∧ has y
  strict : ∀ x, ¬ lt x x
  trans : ∀ ⦃x y z⦄, lt x y → lt y z → lt x z
  full : ∀ ⦃x y⦄, has x → has y → x = y ∨ lt x y ∨ lt y x
  wf : WellFounded lt

namespace Segment

def Below (s t : Segment X) :=
  ∀ ⦃x⦄, s.has x → t.has x ∧ ∀ y, t.lt y x ↔ s.lt y x

def Less (s t : Segment X) := Below s t ∧ ∃ x, t.has x ∧ ¬s.has x

variable {s t d : Segment X} {x y : X}

theorem Below.refl (s : Segment X) : Below s s := fun _ h => ⟨h,fun _ => Iff.rfl⟩

theorem Below.trans (u : Below s t) (v : Below t d) : Below s d := by
  intro x m
  have a := u m;have b := v a.1
  exact ⟨b.1,fun y => (b.2 y).trans (a.2 y)⟩

theorem Below.le (u : Below s t) (e : s.lt x y) : t.lt x y :=
  ((u (s.live e).2).2 x).mpr e

theorem Below.dichotomy (u : Below s t) : s = t ∨ Less s t := by
  by_cases c : ∃ x, t.has x ∧ ¬s.has x
  · exact .inr ⟨u,c⟩
  have v : ∀ x, t.has x → s.has x :=
    fun x h => Classical.byContradiction fun n => c ⟨x,h,n⟩
  have a : s.has = t.has := funext fun x => propext ⟨fun g => (u g).1,v x⟩
  have b : s.lt = t.lt := funext fun x => funext fun y =>
    propext ⟨fun g => u.le g,fun g => ((u (v y (t.live g).2)).2 _).mp g⟩
  left;cases s;cases t;cases a;cases b;rfl

theorem together {p : Segment X → Prop} (chain : NonemptyChain Less p)
    (hs : p s) (ht : p t) : Below s t ∨ Below t s := by
  rcases chain.2 s t hs ht with rfl|u|u
  · exact .inl (.refl _)
  · exact .inl u.1
  exact .inr u.1

theorem transfer {f g : X → X → Prop} (a : Acc f x)
    (ok : X → Prop) (m : ok x)
    (q : ∀ x, ok x → ∀ y, g y x → f y x ∧ ok y) : Acc g x := by
  induction a with
  | intro x _ ih =>
    constructor
    intro y u
    exact ih y (q x m y u).1 (q x m y u).2

def initial (X : Type u) : Segment X where
  has := fun _ => False
  lt := fun _ _ => False
  live := fun _ _ a => False.elim a
  strict := fun _ a => a
  trans := fun _ _ _ a _ => a
  full := fun _ _ a => False.elim a
  wf := ⟨fun _ => ⟨_,fun _ a => False.elim a⟩⟩

def extend (s : Segment X) (z : X) (h : ¬s.has z) : Segment X where
  has := fun x => s.has x ∨ x = z
  lt := fun x y => s.lt x y ∨ (s.has x ∧ y = z)
  live := by
    rintro x y (a|⟨a,b⟩)
    · exact ⟨.inl (s.live a).1,.inl (s.live a).2⟩
    exact ⟨.inl a,.inr b⟩
  strict := by
    rintro x (a|⟨a,rfl⟩)
    · exact s.strict _ a
    exact h a
  trans := by
    rintro x y w (a|⟨a,rfl⟩) (b|⟨b,e⟩)
    · exact .inl (s.trans a b)
    · exact .inr ⟨(s.live a).1,e⟩
    · exact False.elim (h (s.live b).1)
    exact False.elim (h b)
  full := by
    rintro x y (a|rfl) (b|rfl)
    · rcases s.full a b with e|e|e
      · exact .inl e
      · exact .inr (.inl (.inl e))
      exact .inr (.inr (.inl e))
    · exact .inr (.inl (.inr ⟨a,rfl⟩))
    · exact .inr (.inr (.inr ⟨b,rfl⟩))
    exact .inl rfl
  wf := by
    constructor;intro x
    constructor;intro y g
    apply transfer (s.wf.apply y) s.has
    · exact Or.elim g (fun e => (s.live e).1) (fun e => e.1)
    rintro u a v (b|⟨_,rfl⟩)
    · exact ⟨b,(s.live b).1⟩
    exact False.elim (h a)

theorem complete (p : Segment X → Prop) (chain : NonemptyChain Less p) :
    ∃ L, Lub Less p L := by
  let dom := fun x => ∃ s, p s ∧ s.has x
  let r := fun x y => ∃ s, p s ∧ s.lt x y
  have pred (s : Segment X) (a : p s) (x) (b : s.has x) (y) : r y x ↔ s.lt y x := by
    constructor
    · rintro ⟨t, ht, e⟩
      rcases together chain a ht with g|g
      · exact ((g b).2 _).mp e
      exact g.le e
    exact fun e => ⟨s, a, e⟩
  let L : Segment X := {
    has := dom
    lt := r
    live := by
      rintro x y ⟨s,a,e⟩
      exact ⟨⟨s,a,(s.live e).1⟩,⟨s,a,(s.live e).2⟩⟩
    strict := by
      rintro x ⟨s,_,e⟩
      exact s.strict _ e
    trans := by
      rintro x y z g ⟨s,a,e⟩
      exact ⟨s,a,s.trans ((pred s a y (s.live e).1 x).mp g) e⟩
    full := by
      rintro x y ⟨s,a,h⟩ ⟨t,b,k⟩
      rcases together chain a b with g|g
      · exact (t.full (g h).1 k).imp_right
          (Or.imp (fun e => ⟨t,b,e⟩) (fun e => ⟨t,b,e⟩))
      exact (s.full h (g k).1).imp_right
        (Or.imp (fun e => ⟨s,a,e⟩) (fun e => ⟨s,a,e⟩))
    wf := by
      constructor;intro x
      by_cases h : dom x
      · obtain ⟨s,a,k⟩ := h
        apply transfer (s.wf.apply x) s.has k
        intro u v y e
        have f := (pred s a u v y).mp e
        exact ⟨f,(s.live f).1⟩
      constructor
      rintro y ⟨s,a,e⟩
      exact False.elim (h ⟨s,a,(s.live e).2⟩)
  }
  have emb (s) (a : p s) : Below s L :=
    fun x b => ⟨⟨s,a,b⟩,pred s a x b⟩
  refine ⟨L,fun s a => (emb s a).dichotomy,?_⟩
  intro z upper
  apply Below.dichotomy
  rintro x ⟨s,a,b⟩
  have e : Below s z := by
    rcases upper s a with g|g
    · exact g ▸ Below.refl s
    exact g.1
  exact ⟨(e b).1,fun y => ((e b).2 y).trans (pred s a x b y).symm⟩

theorem existsOrder (X : Type u) : ∃ s : Segment X, ∀ x, s.has x := by
  apply Classical.byContradiction
  intro no
  refine noStrictProgress Less ?_ ?_ (initial X) ?_ complete
  · rintro s ⟨_,x,g,h⟩
    exact h g
  · rintro s t d ⟨u,x,a,b⟩ ⟨v,_⟩
    exact ⟨u.trans v,x,(v a).1,b⟩
  intro s
  have h : ∃ z, ¬ s.has z := by
    apply Classical.byContradiction;intro n
    exact no ⟨s,fun x => Classical.byContradiction fun v => n ⟨x,v⟩⟩
  obtain ⟨z,m⟩ := h
  refine ⟨extend s z m,?_,z,.inr rfl,m⟩
  intro x a
  refine ⟨.inl a,fun y => ⟨?_,Or.inl⟩⟩
  rintro (g|⟨_,rfl⟩)
  · exact g
  exact False.elim (m a)

end Segment

#print axioms Segment.existsOrder
end IHMS2.Supply
