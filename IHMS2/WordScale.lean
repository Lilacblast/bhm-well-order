import IHMS2.LayerInduction

namespace IHMS2

universe u v

structure Strict (A : Type u) where
  lt : A → A → Prop
  irr : ∀ x, ¬lt x x
  tr : ∀ ⦃x y z⦄, lt x y → lt y z → lt x z
  total : ∀ x y, x = y ∨ lt x y ∨ lt y x

namespace Strict

variable {A : Type u} {B : Type v} (O : Strict A) (D : Strict B)

def le (x y) := x = y ∨ O.lt x y

theorem asymm {x y} (p : O.lt x y) : ¬ O.lt y x := fun q => O.irr _ (O.tr p q)

theorem rev {x y} : ¬ O.le x y ↔ O.lt y x := by
  constructor
  · intro n
    rcases O.total x y with e|e|e
    · exact False.elim (n (.inl e))
    · exact False.elim (n (.inr e))
    exact e
  rintro e (rfl|k)
  · exact O.irr _ e
  exact O.asymm e k

def scale : Scale A where
  le := O.le
  total := by
    intro x y
    rcases O.total x y with e|e|e
    · exact .inl (.inl e)
    · exact .inl (.inr e)
    exact .inr (.inr e)
  trans := by
    rintro x y z (rfl|h) (rfl|g)
    · exact .inl rfl
    · exact .inr g
    · exact .inr h
    exact .inr (O.tr h g)

def lex : List A → List A → Prop
  | [], [] => False
  | [], _::_ => True
  | _::_, [] => False
  | x::xs,y::ys => O.lt x y ∨ (x = y ∧ lex xs ys)

def words : Strict (List A) where
  lt := O.lex
  irr := by
    intro x
    induction x with
    | nil => exact id
    | cons a x ih =>
      rintro (e|⟨_,e⟩)
      · exact O.irr _ e
      exact ih e
  tr := by
    intro x
    induction x with
    | nil => intro y z;cases y <;> cases z <;> simp [lex]
    | cons a x ih =>
      intro y z
      cases y with
      | nil => simp [lex]
      | cons b y =>
        cases z with
        | nil => simp [lex]
        | cons c z =>
          rintro (l|⟨rfl,p⟩) (k|⟨rfl,q⟩)
          · exact .inl (O.tr l k)
          · exact .inl l
          · exact .inl k
          exact .inr ⟨rfl,ih p q⟩
  total := by
    intro x
    induction x with
    | nil => intro y;cases y <;> simp [lex]
    | cons a x ih =>
      intro y
      cases y with
      | nil => exact .inr (.inr trivial)
      | cons b y =>
        rcases O.total a b with rfl|p|p
        · rcases ih y with e|e|e
          · exact .inl (congrArg _ e)
          · exact .inr (.inl (.inr ⟨rfl,e⟩))
          exact .inr (.inr (.inr ⟨rfl,e⟩))
        · exact .inr (.inl (.inl p))
        exact .inr (.inr (.inl p))

theorem cons {a b : A} {x y : List A} (l : O.le a b) (q : O.words.le x y) :
    O.words.le (a::x) (b::y) := by
  rcases l with rfl|l
  · rcases q with rfl|q
    · exact .inl rfl
    exact .inr (.inr ⟨rfl,q⟩)
  exact .inr (.inl l)

theorem wfWell (wf : WellFounded O.lt) : Well O.le (fun _ => True) := by
  intro f _ bad
  have all (x : A) : ∀ i, f i = x → False := by
    induction x using wf.induction with
    | h x ih =>
      intro i e
      subst x
      exact ih _ (O.rev.mp (bad i (i+1) (by omega))) _ rfl
  exact all _ 0 rfl

theorem bounded (wf : WellFounded O.lt) (n : Nat) :
    Well O.words.le (fun x => x.length ≤ n) := by
  induction n with
  | zero =>
    intro f m bad
    have nil (i) : f i = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (m i))
    exact bad 0 1 (by omega) (.inl ((nil 0).trans (nil 1).symm))
  | succ n ih =>
    intro f m bad
    have ne (i) : f i ≠ [] := by
      intro e
      apply bad i (i+1) (by omega);rw [e];cases f (i+1)
      · exact .inl rfl
      exact .inr trivial
    let g := fun i => (f i).head (ne i)
    let t := fun i => (f i).tail
    have eq (z : List A) (q : z ≠ []) : z = z.head q :: z.tail := by
      cases z with
      | nil => contradiction
      | cons => rfl
    have whole (i) : f i = g i :: t i := eq _ (ne i)
    have small (i) : (t i).length ≤ n := by
      have d := m i;rw [whole,List.length_cons] at d;omega
    obtain ⟨i,j,l,p,q⟩ := Seq.product (r:=O.le) (s:=O.words.le) (f:=g) (g:=t)
      (fun _ _ => O.wfWell wf _ (fun _ => trivial)) (fun _ _ => ih _ (fun _ => small _))
    apply bad i j l
    rw [whole i,whole j];exact O.cons p q

#print axioms bounded
theorem minimum {S P : A → Prop} (w : Well O.le S)
    (sub : ∀ x, P x → S x) (has : ∃ x, P x) : ∃ x, P x ∧ ∀ y, P y → O.le x y := by
  apply Classical.byContradiction
  intro bad
  let X := Subtype P
  have step (x : X) : ∃ y : X, O.lt y.val x.val := by
    apply Classical.byContradiction;intro no
    apply bad
    refine ⟨x.val,x.property,?_⟩
    intro y a
    exact Classical.byContradiction fun n => no ⟨⟨y,a⟩,O.rev.mp n⟩
  let next := fun x => Classical.choose (step x)
  let f := fun n => Nat.rec (motive:=fun _ => X)
    ⟨has.choose,has.choose_spec⟩ (fun _ x => next x) n
  have link (i) : O.lt (f (i+1)).val (f i).val := Classical.choose_spec (step (f i))
  apply w (fun i => (f i).val) (fun i => sub _ (f i).property)
  intro i j e
  apply O.rev.mpr
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ e) with h|rfl
    · exact O.tr (link j) (ih h)
    exact link _

def Sorted (S : A → Prop) : List A → Prop
  | [] => True
  | x::xs => S x ∧ (∀ y ∈ xs, O.le y x) ∧ Sorted S xs

theorem sortedWell {S : A → Prop} (w : Well O.le S) : Well O.words.le (O.Sorted S) := by
  let start := fun (x : A) (xs : List A) =>
    ∃ f : Nat → List A, f 0 = x::xs ∧ (∀ i, O.Sorted S (f i)) ∧ Seq.Thin O.words.le f
  have noEmpty (f : Nat → List A) (b : Seq.Thin O.words.le f) (i : Nat) : f i ≠ [] := by
    intro e;apply b i (i+1) (by omega);rw [e];cases f (i+1)
    · exact .inl rfl
    exact .inr trivial
  have parts (f : Nat → List A) (b : Seq.Thin O.words.le f) (i : Nat) :
      ∃ y ys, f i = y::ys := by
    have h := noEmpty f b i
    cases e : f i
    · exact False.elim (h e)
    exact ⟨_,_,rfl⟩
  intro f m b
  obtain ⟨v,vs,r⟩ := parts f b 0
  let P := fun x => ∃ xs, start x xs
  have sub (x) (p : P x) : S x := by
    obtain ⟨xs,g,e,u,_⟩ := p
    have t := u 0;rw [e] at t;exact t.1
  obtain ⟨x,⟨xs,h⟩,small⟩ := O.minimum (P:=P) w sub ⟨v,vs,f,r,m,b⟩
  have drop (ts) (s : start x ts) : ∃ us, start x us ∧ us.length < ts.length := by
    obtain ⟨g,e,u,c⟩ := s
    have fixed (i) : g i = x :: (g i).tail := by
      obtain ⟨y,ys,d⟩ := parts g c i
      have p : P y := ⟨ys,fun j => g (i+j),d,fun _ => u _,
        fun _ _ a => c _ _ (Nat.add_lt_add_left a i)⟩
      have eq : x = y := by
        rcases small y p with t|t
        · exact t
        cases i with
        | zero => exact (List.cons.inj (e.symm.trans d)).1
        | succ i =>
          apply False.elim;apply c 0 (i+1) (by omega);rw [e,d]
          exact .inr (.inl t)
      rw [d,eq];rfl
    have k : Seq.Thin O.words.le (fun i => (g i).tail) := by
      intro i j a d;apply c _ _ a;rw [fixed i,fixed j]
      exact O.cons (.inl rfl) d
    obtain ⟨y,ys,d⟩ := parts _ k 0
    have startY : start y ys := by
      refine ⟨_,d,?_,k⟩
      intro i
      have t := u i;rw [fixed i] at t;exact t.2.2
    change (g 0).tail = y::ys at d
    rw [e] at d
    change ts = y::ys at d
    have t := u 0;rw [e,d] at t
    have yx := t.2.1 y List.mem_cons_self
    have eq : x = y := by
      rcases small y ⟨ys,startY⟩ with a|a
      · exact a
      exact False.elim (O.rev.mpr a yx)
    subst y
    exact ⟨ys,startY,by rw [d];simp⟩
  obtain ⟨_,⟨l,u,e⟩,lo⟩ := leastWitness (p:=fun n => ∃ ts, start x ts ∧ ts.length = n)
    ⟨xs.length,xs,h,rfl⟩
  obtain ⟨ys,p,a⟩ := drop l u
  exact Nat.not_lt_of_le (lo _ ⟨ys,p,rfl⟩) (e ▸ a)

#print axioms sortedWell

end Strict
end IHMS2
