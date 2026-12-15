import BHM.Standard

namespace BHM
open IHMS2 IHMS2.Columns IHMS2.Copies
variable {L R : Matrix} {p n k i j m : Nat} {X Y Z : Option Matrix}

theorem earlierIrrefl (X) : ¬ Earlier X X := by
  cases X
  · exact fun l => l
  exact matIrrefl

theorem earlierTrans (a : Earlier X Y) (b : Earlier Y Z) : Earlier X Z := by
  cases X <;> cases Y <;> cases Z <;> simp only [Earlier] at * <;> first
    | contradiction
    | trivial
    | exact matTrans a b

theorem earlierTri (X Y) : X = Y ∨ Earlier X Y ∨ Earlier Y X := by
  cases X with
  | none =>
    cases Y
    · exact .inl rfl
    exact .inr (.inr trivial)
  | some x =>
    cases Y with
    | none => exact .inr (.inl trivial)
    | some y =>
      rcases matTri x y with q|q|q
      · exact .inr (.inl q)
      · exact .inl (congrArg some q)
      exact .inr (.inr q)

def order : Strict (Option Matrix) where
  lt := Earlier
  irr := earlierIrrefl
  tr := fun _ _ _ => earlierTrans
  total := earlierTri

theorem noDescent (f : Nat → Option Matrix) (mem : ∀ i, Standard (f i)) :
    ¬ ∀ i j, i < j → Earlier (f j) (f i) := by
  intro bad
  have fin (i) : ∃ l, f (i+1) = some l := by
    have a := bad i (i+1) (Nat.lt_succ_self i)
    cases e : f (i+1) with
    | none => cases t : f i <;> simp [e,t,Earlier] at a
    | some l => exact ⟨l,rfl⟩
  let g i := Classical.choose (fin i)
  have e (i) : f (i+1) = some (g i) := Classical.choose_spec (fin i)
  have gen (i) : Standard (some (g i)) := e i ▸ mem (i+1)
  apply generatedWell g gen
  intro i j lt
  have t := bad (i+1) (j+1) (by omega)
  rw [e,e] at t;exact t

theorem well : Well order.le Standard :=
  fun f a bad => noDescent f a (fun i j l => order.rev.mp (bad i j l))

theorem leastStandard (P : Option Matrix → Prop) (sub : ∀ X, P X → Standard X)
    (nonempty : ∃ X, P X) :
    ∃ X, P X ∧ ∀ Y, P Y → X = Y ∨ Earlier X Y :=
  order.minimum well sub nonempty

abbrev Term := Subtype Standard
def smaller (X Y : Term) := Earlier X.val Y.val

theorem leastTerm (P : Term → Prop) (has : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → x = y ∨ smaller x y := by
  let S X := ∃ a : Standard X, P ⟨X,a⟩
  have hit : ∃ X, S X := by
    obtain ⟨⟨X,m⟩,p⟩ := has
    exact ⟨X,m,p⟩
  obtain ⟨X,⟨a,m⟩,ok⟩ := leastStandard S (fun _ t => t.choose) hit
  refine ⟨⟨X,a⟩,m,?_⟩
  rintro ⟨Y,b⟩ y
  exact (ok Y ⟨b,y⟩).imp_left (fun e => Subtype.ext e)

theorem wellFounded : WellFounded smaller := by
  constructor;intro x
  apply Classical.byContradiction;intro bad
  obtain ⟨y,n,minimal⟩ := leastTerm (fun z => ¬ Acc smaller z) ⟨x,bad⟩
  apply n
  apply Acc.intro
  intro z l
  apply Classical.byContradiction;intro m
  rcases minimal z m with e|t
  · rw [e] at l;exact earlierIrrefl _ l
  exact earlierIrrefl _ (earlierTrans l t)

theorem standardWellOrder :
    WellFounded smaller ∧ (∀ x, ¬smaller x x) ∧
    (∀ x y z, smaller x y → smaller y z → smaller x z) ∧
    (∀ x y, x = y ∨ smaller x y ∨ smaller y x) :=
  ⟨wellFounded,fun _ => earlierIrrefl _,fun _ _ _ => earlierTrans,
    fun x y => (earlierTri x.val y.val).imp_left Subtype.ext⟩

#print axioms noDescent
#print axioms leastStandard
#print axioms leastTerm
#print axioms wellFounded
#print axioms standardWellOrder
end BHM
