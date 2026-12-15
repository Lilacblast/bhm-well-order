import IHMS2.SupplyOrder

namespace IHMS2.Supply

def pair (i j : Nat) := (i+j)*(i+j)+i

theorem pairLess {i j k l : Nat} (a : i+j < k+l) : pair i j < pair k l := by
  have b := Nat.mul_le_mul a a
  change (i+j+1)*(i+j+1) ≤ _ at b
  rw [Nat.succ_mul,Nat.mul_succ] at b
  unfold pair;omega

theorem pairUnique {i j k l : Nat} (a : pair i j = pair k l) : i = k ∧ j = l := by
  have d : i+j = k+l := by
    rcases Nat.lt_trichotomy (i+j) (k+l) with g|g|g
    · exact False.elim ((Nat.ne_of_lt (pairLess g)) a)
    · exact g
    exact False.elim ((Nat.ne_of_gt (pairLess g)) a)
  unfold pair at a;rw [d] at a;omega

universe u v

noncomputable def inverse {A : Type u} {B : Type v} (e : A → B) (none : A) (b : B) : A := by
  classical
  exact if h : ∃ a, e a = b then Classical.choose h else none

def Injective {A : Type u} {B : Type v} (e : A → B) :=
  ∀ ⦃a b⦄, e a = e b → a = b

theorem inverseLeft {A : Type u} {B : Type v} {e : A → B} (inj : Injective e)
    (none a : A) : inverse e none (e a) = a := by
  have h : ∃ z, e z = e a := ⟨a,rfl⟩
  unfold inverse;rw [dif_pos h];exact inj (Classical.choose_spec h)

noncomputable def unpair := inverse (fun x : Nat × Nat => pair x.1 x.2) (0,0)

theorem unpairPair (i j) : unpair (pair i j) = (i,j) := by
  apply inverseLeft (e:=fun x : Nat × Nat => pair x.1 x.2) _ _ (i,j)
  intro x y e
  exact Prod.ext (pairUnique e).1 (pairUnique e).2

abbrev Bytes := Nat → Nat

noncomputable def order : Segment Bytes := Classical.choose (Segment.existsOrder Bytes)

theorem total (x : Bytes) : order.has x := Classical.choose_spec (Segment.existsOrder Bytes) x

theorem least (P : Bytes → Prop) (ex : ∃ x, P x) : ∃ x, P x ∧ ∀ y, order.lt y x → ¬P y := by
  obtain ⟨x,a⟩ := ex
  induction x using order.wf.induction with
  | h x ih =>
    by_cases k : ∃ y, order.lt y x ∧ P y
    · obtain ⟨z,g,v⟩ := k
      exact ih z g v
    exact ⟨x,a,fun y l e => k ⟨y,l,e⟩⟩

def Small (x : Bytes) := ∃ f : Nat → Bytes, ∀ y, order.lt y x → ∃ i, f i = y
abbrev Rank := Subtype Small

def before (x y : Rank) := order.lt x.val y.val

theorem wfRank : WellFounded before :=
  InvImage.wf (fun x : Rank => x.val) order.wf

theorem first : ∃ r : Rank, ∀ x, ¬before x r := by
  obtain ⟨z,_,g⟩ := least (fun _ => True) ⟨fun _ => 0,trivial⟩
  have s : Small z := ⟨fun _ => z,fun y h => False.elim (g y h trivial)⟩
  exact ⟨⟨z,s⟩,fun x h => g x.val h trivial⟩

theorem beyond (f : Nat → Rank) : ∃ r : Rank, ∀ i, before (f i) r := by
  let p := fun i => Classical.choose (f i).property
  let g := fun n => match unpair n with
    | (i,0) => (f i).val
    | (i,j+1) => p i j
  let other := fun y => ¬ ∃ n, g n = y
  have ex : ∃ y, other y := by
    refine ⟨fun n => g n n + 1,?_⟩
    rintro ⟨n,e⟩
    have d : g n n = g n n + 1 := congrFun e n
    omega
  obtain ⟨x,a,b⟩ := least other ex
  have h : Small x :=
    ⟨g,fun y d => Classical.byContradiction fun n => b y d n⟩
  refine ⟨⟨x,h⟩,?_⟩
  intro i
  rcases order.full (total (f i).val) (total x) with e|e|e
  · apply False.elim;apply a
    exact ⟨pair i 0,by simp [g,unpairPair,e]⟩
  · exact e
  obtain ⟨j,r⟩ := Classical.choose_spec (f i).property x e
  apply False.elim;apply a
  exact ⟨pair i (j+1), by simpa only [g,unpairPair] using (show p i j = x from r)⟩

#print axioms beyond

abbrev Stamp := Rank × Bytes

def earlier (s t : Stamp) := before s.1 t.1 ∨ (s.1 = t.1 ∧ order.lt s.2 t.2)

theorem wfStamp : WellFounded earlier := by
  constructor
  rintro ⟨a,b⟩
  induction a using wfRank.induction generalizing b with
  | h a ia =>
    induction b using order.wf.induction with
    | h b ib =>
      constructor
      rintro ⟨c,d⟩ (l|⟨e,l⟩)
      · exact ia c l d
      change c = a at e
      subst c
      exact ib d l

theorem stampTotal (s t : Stamp) : s = t ∨ earlier s t ∨ earlier t s := by
  rcases order.full (total s.1.val) (total t.1.val) with p|p|p
  · have e : s.1 = t.1 := Subtype.ext p
    rcases order.full (total s.2) (total t.2) with q|q|q
    · exact .inl (Prod.ext e q)
    · exact .inr (.inl (.inr ⟨e,q⟩))
    exact .inr (.inr (.inr ⟨e.symm,q⟩))
  · exact .inr (.inl (.inl p))
  exact .inr (.inr (.inl p))

theorem stampTrans {s t u : Stamp} (a : earlier s t) (b : earlier t u) : earlier s u := by
  rcases a with a|⟨a,p⟩ <;> rcases b with b|⟨b,q⟩
  · exact .inl (order.trans a b)
  · exact .inl (b ▸ a)
  · exact .inl (a.symm ▸ b)
  exact .inr ⟨a.trans b,order.trans p q⟩

theorem stampStrict (s : Stamp) : ¬earlier s s := by
  rintro (e|⟨_,e⟩) <;> exact order.strict _ e

theorem rankStrict (s : Rank) : ¬before s s := order.strict _

#print axioms wfStamp
#print axioms stampTotal
#print axioms stampTrans
end IHMS2.Supply
