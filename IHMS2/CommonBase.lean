import IHMS2.FiniteCoverage
import IHMS2.FieldTransport

/- Common-base comparison. No return classification is inferred from
the magnitude of an arbitrary unsupported field. Its phase depends on
the current lower path and the positions strictly before the field. -/
namespace IHMS2.Copies

open Columns Spine Field Letter

def fixed (h : Nat) (R : Rows) (j i : Nat) : Letter :=
  if j < h then
    if Live R j i then num (R j i - R j 0) else star (R j i)
  else num (R j i)

def raised (h : Nat) (a : Nat → Nat) (R : Rows) : Rows := fun j i =>
  R j i + if j < h ∧ Live R j i then a j - R j 0 else 0

def Common (a : Nat → Nat) (h : Nat) (R : Rows) :=
  ∀ j, j < h → R j 0 ≤ a j

def ready (R : Rows) (j i : Nat) :=
  0 ∈ path R j i ∧ ∀ v ∈ path R j i, v < i → Live R j v

instance (R : Rows) (j i : Nat) : Decidable (ready R j i) := by
  unfold ready
  infer_instance

def localCode (h : Nat) (R : Rows) (j i : Nat) : Letter :=
  if j < h ∧ ready R j i then fixed h R j i else num (R j i)

def Before (h : Nat) (R S : Rows) (i j : Nat) :=
  (∀ u, u < i → ∀ a, fixed h R a u = fixed h S a u) ∧
    (∀ a, a < j → fixed h R a i = fixed h S a i)

variable {R S : Rows} {h j i v t n b k : Nat} {a : Nat → Nat}

theorem earlierField (e : Before h R S i j) (v0 : v ≤ i) {u} (l : u < j) :
    fixed h R u v = fixed h S u v := by
  rcases Nat.eq_or_lt_of_le v0 with rfl|p
  · exact e.2 _ l
  exact e.1 v p u

theorem flagEqual (m : j < h) (e : fixed h R j v = fixed h S j v) :
    Live R j v ↔ Live S j v := by
  by_cases r : Live R j v <;> by_cases s : Live S j v <;>
    simp [fixed,m,r,s] at *

theorem flagValue (m : j < h) (e : fixed h R j v = fixed h S j v)
    (r : Live R j v) : R j v - R j 0 = S j v - S j 0 := by
  have s := (flagEqual m e).mp r
  simpa [fixed,m,r,s] using e

theorem baseBelow (l : Live R j v) : R j 0 ≤ R j v := by
  by_cases z : v = 0
  · subst v; exact Nat.le_refl _
  exact Nat.le_of_lt (activeAbove l z)

theorem pathsAligned (e : Before h R S i j) (low : j < h)
    (inside : 0 ∈ path R j i) : path R j i = path S j i := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have pr : Live R j i := inside
    have align := ih ⟨e.1,fun a l => e.2 _ (by omega)⟩ (by omega) (mem_of_records pr)
    have values (x) (mx : x ∈ path R j i) :
        R j x - R j 0 = S j x - S j 0 ∧ R j 0 ≤ R j x ∧ S j 0 ≤ S j x := by
      have eq := earlierField e (pathLimit mx) (u:=j) (by omega)
      have lr := activeBefore pr mx
      exact ⟨flagValue (by omega) eq lr,baseBelow lr,baseBelow ((flagEqual (by omega) eq).mp lr)⟩
    rw [path,path,← align]
    apply recordsOn
    intro x mx y my
    have l := values x mx
    have r := values y my
    omega

theorem readyOfLive (e : Live R j i) : ready R j i :=
  ⟨mem_of_records e,fun _ m _ => activeBefore e m⟩

theorem readyTogether (e : Before h R S i j) (low : j < h) :
    ready R j i ↔ ready S j i := by
  have push : ∀ {T U : Rows}, Before h T U i j → ready T j i → ready U j i := by
    intro T U p a
    have eq := pathsAligned p low a.1
    refine ⟨eq ▸ a.1,?_⟩
    intro v mv l
    exact (flagEqual low (p.1 v l j)).mp (a.2 v (eq ▸ mv) l)
  exact ⟨push e,push ⟨fun u l a => (e.1 u l a).symm,fun a l => (e.2 a l).symm⟩⟩

theorem firstLow (e : ready R j i) (off : ¬ Live R j i) :
    R j i ≤ R j 0 := by
  obtain ⟨p,a⟩ := startZero e.1
  obtain ⟨v,m,l,b⟩ := hasExit off a
  have mv : v ∈ path R j i := by rw [a]; exact List.mem_cons_of_mem _ m
  rcases Nat.eq_or_lt_of_le (pathLimit mv) with eq|sm
  · exact eq ▸ l
  exact False.elim (b (e.2 v mv sm))

#print axioms pathsAligned
#print axioms readyTogether
#print axioms firstLow

theorem Before.flip (e : Before h R S i j) : Before h S R i j :=
  ⟨fun u l a => (e.1 u l a).symm,fun a l => (e.2 a l).symm⟩

theorem localLt (e : Before h R S i j) :
    lt (localCode h R j i) (localCode h S j i) ↔
    lt (fixed h R j i) (fixed h S j i) := by
  by_cases low : j < h
  · have eq := readyTogether e low
    by_cases r : ready R j i
    · simp [localCode,low,r,eq.mp r]
    have s := mt eq.mpr r
    have r0 := mt readyOfLive r
    have s0 := mt readyOfLive s
    simp [localCode,low,r,s,fixed,r0,s0,lt]
  simp [localCode,fixed,low]

theorem mixed (s : Common a h S) (e : Before h R S i j) (low : j < h)
    (r : Live R j i) (off : ¬ Live S j i) :
    S j i < R j i + (a j - R j 0) := by
  have rs := (readyTogether e low).mp (readyOfLive r)
  have l := firstLow rs off
  have bound := s j low
  have rise := activeAbove r (fun hi => off (hi ▸ liveZero _ _))
  omega

theorem commonLt (aR : Common a h R) (aS : Common a h S) (e : Before h R S i j) :
    raised h a R j i < raised h a S j i ↔ lt (fixed h R j i) (fixed h S j i) := by
  by_cases low : j < h
  · have ra := aR j low
    have sa := aS j low
    by_cases r : Live R j i
    · by_cases s : Live S j i
      · have x := baseBelow r
        have y := baseBelow s
        simp [raised,fixed,low,r,s,lt]
        omega
      have t := mixed aS e low r s
      simp [raised,fixed,low,r,s,lt]
      omega
    by_cases s : Live S j i
    · have t := mixed aR e.flip low s r
      simpa [raised,fixed,low,r,s,lt] using t
    simp [raised,fixed,low,r,s,lt]
  simp [raised,fixed,low,lt]

theorem sameLetter {r s p q : Letter} (l : lt r s ↔ lt p q)
    (g : lt s r ↔ lt q p) : r = s ↔ p = q := by
  constructor
  · intro e
    rcases Field.total p q with eq|lo|hi
    · exact eq
    · exact False.elim (apart _ _ (l.mpr lo) e)
    exact False.elim (apart _ _ (g.mpr hi) e.symm)
  intro e
  rcases Field.total r s with eq|lo|hi
  · exact eq
  · exact False.elim (apart _ _ (l.mp lo) e)
  exact False.elim (apart _ _ (g.mp hi) e.symm)

theorem commonEq (aR : Common a h R) (aS : Common a h S) (e : Before h R S i j) :
    raised h a R j i = raised h a S j i ↔ fixed h R j i = fixed h S j i := by
  have m := sameLetter (r:=num (raised h a R j i)) (s:=num (raised h a S j i))
    (commonLt aR aS e) (commonLt aS aR e.flip)
  simpa using m

theorem localEq (e : Before h R S i j) :
    localCode h R j i = localCode h S j i ↔ fixed h R j i = fixed h S j i :=
  sameLetter (localLt e) (localLt e.flip)

#print axioms commonLt
#print axioms localEq

abbrev Codes := Nat → Nat → Letter

def EarlierCode (F G : Codes) (i j : Nat) :=
  (∀ u, u < i → ∀ a, F a u = G a u) ∧ (∀ a, a < j → F a i = G a i)

def Dict (F : Codes) (n : Nat) (G : Codes) (b : Nat) :=
  (n < b ∧ ∀ i, i < n → ∀ j, F j i = G j i) ∨
  ∃ i j, i < n ∧ i < b ∧ EarlierCode F G i j ∧ lt (F j i) (G j i)

def Exact (F G L M : Codes) :=
  ∀ i j, EarlierCode L M i j →
    (F j i = G j i ↔ L j i = M j i) ∧ (lt (F j i) (G j i) ↔ lt (L j i) (M j i))

variable {F G L M : Codes}

theorem Exact.orig (e : Exact F G L M) (a : EarlierCode F G i j) :
    EarlierCode L M i j := by
  induction i using Nat.strongRecOn generalizing j with
  | ind i ih =>
    have q : ∀ v, v < i → ∀ k, L k v = M k v := by
      intro v l k
      have eq : EarlierCode F G v k :=
        ⟨fun u h => a.1 u (Nat.lt_trans h l),fun u _ => a.1 v l u⟩
      exact (e v k (ih v l eq)).1.mp (a.1 v l k)
    refine ⟨q,?_⟩
    intro k
    induction k using Nat.strongRecOn with
    | ind k hi =>
      intro l
      exact (e i k ⟨q,fun u lt => hi u lt (Nat.lt_trans lt l)⟩).1.mp (a.2 _ l)

theorem Exact.back (e : Exact F G L M) : Exact L M F G := by
  intro i j a
  have b := e i j (e.orig a)
  exact ⟨b.1.symm,b.2.symm⟩

theorem Exact.toDict (e : Exact F G L M) (d : Dict F n G b) : Dict L n M b := by
  rcases d with ⟨l,m⟩|⟨i,j,u,v,pr,fr⟩
  · left
    refine ⟨l,?_⟩
    intro i h j
    have p : EarlierCode F G i j :=
      ⟨fun v r => m v (Nat.lt_trans r h),fun v _ => m i h v⟩
    exact (e i j (e.orig p)).1.mp (m i h j)
  have p := e.orig pr
  exact Or.inr ⟨i,j,u,v,p,(e i j p).2.mp fr⟩

theorem Exact.dict (e : Exact F G L M) : Dict F n G b ↔ Dict L n M b :=
  ⟨e.toDict,e.back.toDict⟩

theorem localDict :
    Dict (localCode h R) n (localCode h S) b ↔ Dict (fixed h R) n (fixed h S) b :=
  Exact.dict (fun _ _ e => ⟨localEq e,localLt e⟩)

def ordinary (R : Rows) : Codes := fun j i => num (R j i)

theorem ordinaryDict :
    Dict (ordinary R) n (ordinary S) b ↔ MatLT (cols R 0 n) (cols S 0 b) := by
  have out : Dict (ordinary R) n (ordinary S) b ↔
      (n < b ∧ SameUntil R S n) ∨ ∃ i j, i < n ∧ i < b ∧ First R S i j := by
    simp only [Dict,ordinary,num.injEq,EarlierCode,SameUntil,First,lt,and_assoc]
  rw [out]
  constructor
  · rintro (⟨l,m⟩|⟨i,j,q,r,g⟩)
    · exact prefixLen l m
    exact firstAt g q r
  intro d
  rcases splitWords R S (min n b) with s|⟨i,l,j,f|f⟩
  · rcases Nat.lt_trichotomy n b with l|l|l
    · exact Or.inl ⟨l,by rwa [Nat.min_eq_left (Nat.le_of_lt l)] at s⟩
    · subst b
      rw [Nat.min_self] at s
      rw [equalLen s] at d
      exact False.elim (matIrrefl d)
    rw [Nat.min_eq_right (Nat.le_of_lt l)] at s
    exact False.elim (matAsym d (prefixLen l (fun v m a => (s v m a).symm)))
  · exact Or.inr ⟨i,j,by omega,by omega,f⟩
  exact False.elim (matAsym d (firstAt f (by omega) (by omega)))

theorem commonBase (ar : Common a h R) (as' : Common a h S) :
    MatLT (cols (raised h a R) 0 n) (cols (raised h a S) 0 b) ↔
    Dict (fixed h R) n (fixed h S) b := by
  rw [← ordinaryDict]
  apply Exact.dict
  intro i j e
  exact ⟨by simp only [ordinary,num.injEq]; exact commonEq ar as' e,commonLt ar as' e⟩

#print axioms commonBase
#print axioms localDict

def shared (R S : Rows) := fun j => max (R j 0) (S j 0)

theorem equalShift (l : j ≤ h) (eq : ∀ v, j ≤ v → v < h → R v 0 = a v) :
    raised h a R = raised j a R := by
  funext v x
  by_cases lo : v < j
  · simp [raised,lo,Nat.lt_of_lt_of_le lo l]
  by_cases hi : v < h
  · have e := eq v (Nat.le_of_not_gt lo) hi
    simp [raised,e,lo]
  simp [raised,lo,hi]

theorem bridge (l : j ≤ h) (eq : ∀ v, j ≤ v → v < h → R v 0 = S v 0) :
    Dict (fixed h R) n (fixed h S) b ↔ Dict (fixed j R) n (fixed j S) b := by
  have cs : ∀ i, Common (shared R S) i S := fun _ v _ => Nat.le_max_right _ _
  have cr : ∀ i, Common (shared R S) i R := fun _ v _ => Nat.le_max_left _ _
  have er : ∀ v, j ≤ v → v < h → R v 0 = shared R S v := by
    intro v x y
    simp [shared,eq v x y]
  have es : ∀ v, j ≤ v → v < h → S v 0 = shared R S v := by
    intro v x y
    simp [shared,eq v x y]
  rw [← commonBase (cr h) (cs h),← commonBase (cr j) (cs j),
    equalShift l er,equalShift l es]

theorem localBridge (l : j ≤ h) (eq : ∀ v, j ≤ v → v < h → R v 0 = S v 0) :
    Dict (localCode h R) n (localCode h S) b ↔
    Dict (localCode j R) n (localCode j S) b := by
  rw [localDict,localDict,bridge l eq]

def anchor (R : Rows) (t : Nat) := fun j => R j t

theorem targetEq : raised h (anchor R t) (drop R t) = drop R t := by
  funext j i
  simp [raised,anchor,drop]

theorem sourceEq : raised h (anchor R t) R = rebase R t h R := rfl

theorem commonTarget (src : Earlier R t h) :
    MatLT (cols (drop R t) 0 n) (cols (rebase R t h R) 0 b) ↔
    Dict (localCode h (drop R t)) n (localCode h R) b := by
  have cs : Common (anchor R t) h R := fun j l => baseBelow (src j l)
  have ct : Common (anchor R t) h (drop R t) := fun _ _ => Nat.le_refl _
  have q := commonBase (n:=n) (b:=b) ct cs
  rw [targetEq,sourceEq] at q
  rw [localDict]
  exact q

theorem exactCoverage {len} (P : Matrix) (nz : t ≠ 0) (src : Earlier R t h)
    (ph : 0 < h) (pos : 0 < len) (l : len < b) (total : len ≤ n)
    (exit : len < n → R 0 (t+len) ≤ R 0 t) :
    (∃ k, Covers P R t h n k) ↔
      Dict (localCode h (drop R t)) len (localCode h R) b :=
  (coneTest P nz src ph pos l total exit).trans (commonTarget src)

#print axioms bridge
#print axioms localBridge
#print axioms exactCoverage

end IHMS2.Copies
