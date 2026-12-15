import Std

/- The ordered finite alphabet visible in a comparison. A tag rank
includes the full ordered stamp, not its natural payload. Finite supports
embed in Nat simultaneously with all the cut levels in use. -/
namespace IHMS2.Field

inductive Letter where
  | tag (rank data : Nat)
  | star (data : Nat)
  | num (data : Nat)
deriving DecidableEq, Repr

open Letter

def lt : Letter → Letter → Prop
  | tag s n, tag t m => s < t ∨ (s = t ∧ n < m)
  | tag .., _ => True
  | star n, star m => n < m
  | star _, num _ => True
  | num n, num m => n < m
  | _, _ => False

theorem apart (x y) (l : lt x y) : x ≠ y := by
  intro e; subst y; cases x <;> simp [lt] at l

theorem total (x y) : x = y ∨ lt x y ∨ lt y x := by
  cases x <;> cases y <;> simp [lt] <;> omega

theorem tr {x y z} (l : lt x y) (r : lt y z) : lt x z := by
  cases x <;> cases y <;> cases z <;> simp [lt] at * <;> omega

def old (s : Nat) : Letter → Prop
  | tag i _ => i < s
  | _ => True

def raw : Letter → Prop
  | star _ => False
  | _ => True

/-- Rebase an ordinary input at a global base. -/
def shift (s a : Nat) : Letter → Letter
  | num n => if n ≤ a then tag s n else num (n-a)
  | x => x

/-- Calculate the local cone field when its preceding path is active. -/
def relative (b : Nat) : Letter → Letter
  | num n => if n ≤ b then star n else num (n-b)
  | x => x

/-- Translate a local cone field for an active global rebasing. -/
def transfer (s a : Nat) : Letter → Letter
  | star n => if n ≤ a then tag s n else star (n-a)
  | x => x

theorem commutes (s : Nat) {a b} (le : a ≤ b) {x} (rx : raw x) :
    relative (b-a) (shift s a x) = transfer s a (relative b x) := by
  cases x with
  | tag i n => rfl
  | star n => contradiction
  | num n =>
    by_cases p : n ≤ a
    · simp [shift,relative,transfer,p,Nat.le_trans p le]
    by_cases q : n ≤ b
    · simp [shift,relative,transfer,p,q,show n-a ≤ b-a by omega]
    simp [shift,relative,transfer,p,q,show ¬ n-a ≤ b-a by omega,
      show n-a-(b-a) = n-b by omega]

theorem shiftLt {s a x y} (ox : old s x) (oy : old s y) (rx : raw x) (ry : raw y) :
    lt (shift s a x) (shift s a y) ↔ lt x y := by
  cases x <;> cases y <;> simp [shift,raw,old] at *
  all_goals (repeat' split) <;> simp [lt] <;> omega

theorem transferLt {s a x y} (ox : old s x) (oy : old s y) :
    lt (transfer s a x) (transfer s a y) ↔ lt x y := by
  cases x <;> cases y <;> simp [transfer,old] at *
  all_goals (repeat' split) <;> simp [lt] <;> omega

theorem relativeOld {s b x} (h : old s x) : old s (relative b x) := by
  cases x with
  | num n => by_cases le : n ≤ b <;> simp [relative,le,old]
  | tag i n => exact h
  | star n => exact h

theorem initialLt {s a b c x y} (ab : a ≤ b) (ac : a ≤ c)
    (ox : old s x) (oy : old s y) (rx : raw x) (ry : raw y) :
    lt (relative (b-a) (shift s a x)) (relative (c-a) (shift s a y)) ↔
    lt (relative b x) (relative c y) := by
  rw [commutes s ab rx,commutes s ac ry]
  exact transferLt (relativeOld ox) (relativeOld oy)

#print axioms initialLt
#print axioms shiftLt

inductive Phase where
  | both
  | outer
  | off
deriving DecidableEq

def before : Phase → Nat → Letter → Letter
  | .both, b, x => relative b x
  | _, _, x => x

def after : Phase → Nat → Nat → Nat → Letter → Letter
  | .both, s, a, b, x => relative (b-a) (shift s a x)
  | .outer, s, a, _, x => shift s a x
  | .off, _, _, _, x => x

/-- Advance using the field as it appeared in the old local cone. -/
def advance : Phase → Nat → Letter → Phase
  | .off, _, _ => .off
  | _, _, tag .. => .off
  | .both, _, num _ => .both
  | .both, a, star n => if n ≤ a then .off else .outer
  | .outer, a, num n => if n ≤ a then .off else .outer
  | .outer, _, star _ => .off

/-- Calculate the same state from the unmodified absolute input. -/
def next : Phase → Nat → Nat → Letter → Phase
  | .off, _, _, _ => .off
  | .both, a, b, num n => if n ≤ a then .off else if n ≤ b then .outer else .both
  | .outer, a, _, num n => if n ≤ a then .off else .outer
  | _, _, _, _ => .off

theorem nextEq (p : Phase) {a b x} (ab : a ≤ b) (rx : raw x) :
    next p a b x = advance p a (before p b x) := by
  cases x with
  | tag i n => cases p <;> rfl
  | star n => contradiction
  | num n =>
    by_cases ha : n ≤ a
    · cases p <;> simp [next,before,relative,advance,ha,Nat.le_trans ha ab]
    by_cases hb : n ≤ b <;> cases p <;> simp [next,before,relative,advance,ha,hb]

theorem phaseLt (p : Phase) {s a b c x y} (ab : a ≤ b) (ac : a ≤ c)
    (ox : old s x) (oy : old s y) (rx : raw x) (ry : raw y) :
    lt (after p s a b x) (after p s a c y) ↔ lt (before p b x) (before p c y) := by
  cases p with
  | both => exact initialLt ab ac ox oy rx ry
  | outer => exact shiftLt ox oy rx ry
  | off => exact Iff.rfl

theorem phaseEq (p : Phase) {s a b c x y} (ab : a ≤ b) (ac : a ≤ c)
    (ox : old s x) (oy : old s y) (rx : raw x) (ry : raw y) :
    after p s a b x = after p s a c y ↔ before p b x = before p c y := by
  have lr := phaseLt p ab ac ox oy rx ry
  have rl := phaseLt p ac ab oy ox ry rx
  constructor
  · intro eq
    rcases total (before p b x) (before p c y) with e|l|r
    · exact e
    · exact False.elim (apart _ _ (lr.mpr l) eq)
    exact False.elim (apart _ _ (rl.mpr r) eq.symm)
  intro eq
  rcases total (after p s a b x) (after p s a c y) with e|l|r
  · exact e
  · exact False.elim (apart _ _ (lr.mp l) eq)
  exact False.elim (apart _ _ (rl.mp r) eq.symm)

def Lex : List Letter → List Letter → Prop
  | [], [] => False
  | [], _::_ => True
  | _::_, [] => False
  | x::xs,y::ys => lt x y ∨ (x = y ∧ Lex xs ys)

def read (view : Phase → Nat → Letter → Letter) (a b : Nat) :
    Phase → List Letter → List Letter
  | _, [] => []
  | p, x::xs => view p b x :: read view a b (next p a b x) xs

def valid (s : Nat) (xs : List Letter) := ∀ x ∈ xs, old s x ∧ raw x

theorem pathLt (p : Phase) {s a b c xs ys} (ab : a ≤ b) (ac : a ≤ c)
    (ox : valid s xs) (oy : valid s ys) :
    Lex (read (fun q => after q s a) a b p xs) (read (fun q => after q s a) a c p ys) ↔
    Lex (read before a b p xs) (read before a c p ys) := by
  induction xs generalizing p ys with
  | nil => cases ys <;> exact Iff.rfl
  | cons x xs ih =>
    cases ys with
    | nil => exact Iff.rfl
    | cons y ys =>
      have hx := ox x List.mem_cons_self
      have hy := oy y List.mem_cons_self
      simp only [read,Lex,phaseLt p ab ac hx.1 hy.1 hx.2 hy.2,
        phaseEq p ab ac hx.1 hy.1 hx.2 hy.2]
      by_cases e : before p b x = before p c y
      · have q : next p a b x = next p a c y := by
          rw [nextEq p ab hx.2,nextEq p ac hy.2,e]
        rw [q,ih _ (fun v m => ox v (List.mem_cons_of_mem _ m))
          (fun v m => oy v (List.mem_cons_of_mem _ m))]
      simp [e]

#print axioms pathLt

/-- A schedule says at which aligned fields a real rank is also cut.
A formal exit always terminates the word. -/
abbrev Schedule := Nat → Option Nat

def hit : Option Nat → Letter → Bool
  | _, star _ => true
  | some a, tag i _ => decide (a ≤ i)
  | _, _ => false

def clip (t : Schedule) (i : Nat) : List Letter → List Letter
  | [] => []
  | x::xs => if hit (t i) x then [star 0] else x::clip t (i+1) xs

def base : Schedule := fun _ => none

def Word (l : List Letter) := clip base 0 l = l

def weak (l r : List Letter) := l = r ∨ Lex l r

theorem clipClip (t u v : Schedule)
    (h : ∀ i x, hit (v i) x = (hit (t i) x || hit (u i) x))
    (i : Nat) (l : List Letter) : clip t i (clip u i l) = clip v i l := by
  induction l generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases a : hit (t i) x <;> cases b : hit (u i) x <;>
      simp [clip,h,a,b,ih,show hit (t i) (star 0) = true by cases t i <;> rfl]

theorem clippedWord (t : Schedule) (l) : Word (clip t 0 l) := by
  apply clipClip
  intro i x
  cases x <;> cases h : t i <;> simp [hit,base]

theorem leftStop {t : Option Nat} {x y}
    (xy : lt x y) (a : hit t x = true) (b : hit t y = false) : lt (star 0) y := by
  cases t <;> cases x <;> cases y <;> simp [lt,hit] at * <;> omega

theorem rightStop {t : Option Nat} {x y}
    (xy : lt x y) (a : hit t x = false) (b : hit t y = true) : lt x (star 0) := by
  cases t <;> cases x <;> cases y <;> simp [lt,hit] at * <;> omega

theorem clipMono (t : Schedule) (i : Nat) {l r} (h : weak l r) :
    weak (clip t i l) (clip t i r) := by
  rcases h with e|h
  · rw [e]; exact Or.inl rfl
  induction l generalizing i r with
  | nil =>
    cases r with
    | nil => exact Or.inl rfl
    | cons y ys => rw [clip,clip]; split <;> exact Or.inr True.intro
  | cons x xs ih =>
    cases r with
    | nil => contradiction
    | cons y ys =>
      rw [clip,clip]
      rcases h with lt'|⟨eq,l'⟩
      · cases hx : hit (t i) x <;> cases hy : hit (t i) y
        · exact Or.inr (Or.inl lt')
        · exact Or.inr (Or.inl (rightStop lt' hx hy))
        · exact Or.inr (Or.inl (leftStop lt' hx hy))
        exact Or.inl rfl
      subst y
      split
      · exact Or.inl rfl
      rcases ih (i+1) l' with e|d
      · rw [e]; exact Or.inl rfl
      exact Or.inr (Or.inr ⟨rfl,d⟩)

theorem clipUp (t : Schedule) (i : Nat) (l) :
    weak (clip base i l) (clip t i l) := by
  induction l generalizing i with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    cases x with
    | star n => simp [weak,clip,base,hit]
    | tag a n =>
      rw [clip,clip,if_neg (by simp [base,hit])]
      split
      · exact Or.inr (Or.inl True.intro)
      rcases ih (i+1) with e|l
      · exact Or.inl (congrArg (List.cons _) e)
      exact Or.inr (Or.inr ⟨rfl,l⟩)
    | num n =>
      rw [clip,clip,if_neg (by simp [base,hit]),if_neg (by cases t i <;> simp [hit])]
      rcases ih (i+1) with e|l
      · exact Or.inl (congrArg (List.cons _) e)
      exact Or.inr (Or.inr ⟨rfl,l⟩)

theorem extensive (t : Schedule) {l} (w : Word l) : weak l (clip t 0 l) := by
  have h := clipUp t 0 l
  rw [w] at h
  exact h

#print axioms clipClip
#print axioms clipMono
#print axioms extensive

/-- A schedule marking more rows can be composed with an earlier cut
if it leaves the earlier result unchanged. -/
theorem extraRows {u t : Schedule}
    (inc : ∀ i x, hit (t i) x = true → hit (u i) x = true)
    {l w} (first : clip t 0 l = w) (old : clip u 0 w = w) :
    clip u 0 l = w := by
  have h : ∀ i x, hit (u i) x = (hit (u i) x || hit (t i) x) := by
    intro i x
    cases e : hit (t i) x
    · simp
    simp [inc i x e]
  rw [← clipClip u t u h,first,old]

/-- A test word with no formal field separates the original cone and its
first-formal-exit prefix in exactly the same way. -/
theorem separator {l r} (real : ∀ x ∈ r, raw x) :
    (Lex (clip base 0 l) r ↔ Lex l r) ∧ (Lex r (clip base 0 l) ↔ Lex r l) := by
  suffices ∀ i, (Lex (clip base i l) r ↔ Lex l r) ∧
      (Lex r (clip base i l) ↔ Lex r l) from this 0
  intro i
  induction l generalizing i r with
  | nil => exact ⟨Iff.rfl,Iff.rfl⟩
  | cons x xs ih =>
    cases r with
    | nil => cases x <;> simp [clip,base,hit,Lex]
    | cons y ys =>
      have ry := real _ List.mem_cons_self
      have tail := ih (r:=ys) (fun a m => real _ (List.mem_cons_of_mem _ m)) (i+1)
      cases x with
      | star n => cases y <;> simp [raw,clip,base,hit,Lex,lt] at *
      | tag a n =>
        rw [clip,if_neg (by simp [base,hit])]
        simp [Lex,tail]
      | num n =>
        rw [clip,if_neg (by simp [base,hit])]
        simp [Lex,tail]

theorem transferCut {s a α x} (low : old α x) (high : α ≤ s) :
    if hit none x then hit (some α) (transfer s a x) = true
    else transfer s a x = x ∧ hit (some α) x = false := by
  cases x with
  | num n => simp [hit,transfer]
  | tag t n =>
    have l : t < α := low
    simp [hit,transfer,Nat.not_le_of_lt l]
  | star n =>
    by_cases le : n ≤ a <;> simp [hit,transfer,le,high]

/-- No constraints on the suffix are needed once the first exit has
been recognized on both sides. -/
inductive Compatible (t : Schedule) : Nat → List Letter → List Letter → Prop where
  | last {i} : Compatible t i [] []
  | matchField {i x xs ys} : raw x → hit (t i) x = false →
      Compatible t (i+1) xs ys → Compatible t i (x::xs) (x::ys)
  | terminate {i n y xs ys} : hit (t i) y = true →
      Compatible t i (star n :: xs) (y::ys)

theorem restore {t i l r} (h : Compatible t i l r) :
    clip t i r = clip base i l := by
  induction h with
  | last => rfl
  | @matchField i x xs ys rx e _ ih =>
    have b : hit (base i) x = false := by cases x <;> simp [hit,base,raw] at *
    rw [clip,clip,if_neg (by simp [e]),if_neg (by simp [b]),ih]
  | terminate e => rw [clip,if_pos e]; rfl

#print axioms separator
#print axioms restore
#print axioms extraRows

end IHMS2.Field
