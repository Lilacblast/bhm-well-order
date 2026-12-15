import BHM.LoadedArrays

namespace BHM.Engine
open IHMS2 IHMS2.Columns IHMS2.Copies IHMS2.Spine
variable {M N : Rows} {L R : Matrix} {p n k i j b s r d t x y h u w m : Nat}
variable {a b' : Data} {X Y Z : Option Data}

def lt : Option Data → Option Data → Bool
  | none,_ => false
  | some _,none => true
  | some l,some r => matLT l r

def canonical := Option.map (List.map trim)

theorem ltIff (a : Proper X) (b : Proper Y) :
    lt X Y = true ↔ BHM.Earlier (decode X) (decode Y) := by
  cases X with
  | none => cases Y <;> simp [lt,decode,BHM.Earlier]
  | some u =>
    cases Y with
    | none => exact iff_of_true rfl trivial
    | some v => exact matSign (a _ rfl) (b _ rfl)

theorem canonicalRead (X) : decode (canonical X) = decode X := by
  cases X with
  | none => rfl
  | some u => simp [decode,canonical,read,List.map_map,Function.comp_def,unpadTrim]

theorem properCanonical (a : Proper X) : Proper (canonical X) := by
  cases X with
  | none => intro x e;cases e
  | some u =>
    rintro x e;cases e
    intro v m
    obtain ⟨y,t,rfl⟩ := List.mem_map.mp m
    obtain ⟨b,bs,rfl⟩ := List.exists_cons_of_ne_nil (a u rfl y t)
    simp [trim]

theorem trimmedRead (l : proper a) (t : proper b') (e : read a = read b') :
    a.map trim = b'.map trim := by
  induction a generalizing b' with
  | nil => cases b' <;> simp_all [read]
  | cons x xs ih =>
    cases b' with
    | nil => simp [read] at e
    | cons y ys =>
      obtain ⟨h,g⟩ := List.cons.inj e
      rw [List.map_cons,List.map_cons,(trimEq (l _ List.mem_cons_self)
        (t _ List.mem_cons_self)).mpr h]
      exact congrArg (List.cons (trim y)) (ih (fun _ m => l _ (List.mem_cons_of_mem _ m))
        (fun _ m => t _ (List.mem_cons_of_mem _ m)) g)

theorem canonicalEq (a : Proper X) (b : Proper Y) :
    canonical X = canonical Y ↔ decode X = decode Y := by
  constructor
  · intro e;rw [← canonicalRead X,← canonicalRead Y,e]
  cases X with
  | none => cases Y <;> simp [canonical,decode]
  | some u =>
    cases Y with
    | none => simp [canonical,decode]
    | some v => exact fun e => congrArg some (trimmedRead (a u rfl) (b v rfl) (Option.some.inj e))

/-- Only the actual top and its iterated outputs. -/
inductive Reach : Option Data → Prop where
  | top : Reach none
  | more {X : Option Data} (k : Nat) : Reach X → Reach (step X k)

theorem reachZero : Reach (some []) := by
  have e : step (step (step none 0) 0) 0 = some [] := by decide
  rw [← e];exact .more _ (.more _ (.more _ .top))

theorem Reach.domain (t : Reach X) : Proper X ∧ BHM.Standard (decode X) := by
  induction t with
  | top => exact ⟨(fun _ e => by cases e),.limit⟩
  | more k _ ih => exact stepStandard ih.1 ih.2 k

theorem reachIff {A : Option Matrix} :
    BHM.Standard A ↔ ∃ X, Reach X ∧ decode X = A := by
  constructor
  · intro a
    induction a with
    | limit => exact ⟨_,.top,rfl⟩
    | zero => exact ⟨_,reachZero,rfl⟩
    | @move A k B _ s ih =>
      obtain ⟨X,m,rfl⟩ := ih
      have d := m.domain
      exact ⟨_,.more k m,((stepCorrect d.1 d.2 k).2.unique s)⟩
  rintro ⟨X,m,rfl⟩
  exact m.domain.2

theorem stepEquiv (a : Proper X) (b : Proper Y) (u : BHM.Standard (decode X))
    (v : BHM.Standard (decode Y)) (e : canonical X = canonical Y) (k) :
    canonical (step X k) = canonical (step Y k) := by
  obtain ⟨l,s⟩ := stepCorrect a u k
  obtain ⟨t,z⟩ := stepCorrect b v k
  rw [(canonicalEq a b).mp e] at s
  exact (canonicalEq l t).mpr (s.unique z)

theorem rawNoDescent (f : Nat → Option Data) (a : ∀ i, Reach (f i)) :
    ¬ ∀ i j, i < j → lt (f j) (f i) = true := by
  intro bad
  apply BHM.noDescent (decode ∘ f) (fun i => (a i).domain.2)
  exact fun i j t => (ltIff (a j).domain.1 (a i).domain.1).mp (bad i j t)

def Displayed (X : Option Data) := ∃ Y, Reach Y ∧ canonical Y = X

theorem displayedIff :
    Displayed X ↔ Proper X ∧ canonical X = X ∧ BHM.Standard (decode X) := by
  constructor
  · rintro ⟨Y,m,rfl⟩
    have t := properCanonical m.domain.1
    exact ⟨t,(canonicalEq t m.domain.1).mpr (canonicalRead Y),by rw [canonicalRead];exact m.domain.2⟩
  rintro ⟨a,e,m⟩
  obtain ⟨Y,t,s⟩ := reachIff.mp m
  exact ⟨Y,t,((canonicalEq t.domain.1 a).mpr s).trans e⟩

#print axioms ltIff
#print axioms canonicalEq
#print axioms reachIff
#print axioms stepEquiv
#print axioms rawNoDescent
#print axioms displayedIff
end BHM.Engine
