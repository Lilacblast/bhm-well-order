import IHMS2.RealField
import BHM.OriginalStage

namespace IHMS2.Real
open Cell Supply Marked Copies Link

abbrev Canvas := Nat → Nat → Cell

structure Site where
  E : Layout
  T : Canvas
  a : Rank
  r : Nat

variable {E : Layout} {T : Canvas} {u : Window} {x y r h j v n k i : Nat}

noncomputable def paint (T : Canvas) (u : Window) : Sheet :=
  fun j i => render u (T j i)

def number : Cell → Nat
  | num n => n
  | _ => 0

def cols (T : Canvas) : Rows := fun j i => match T j i with
  | num n => n + 1
  | _ => 0

@[simp] theorem keyPaint (T : Canvas) (u : Window) : keys (paint T u) = cols T := by
  funext j i;unfold keys paint cols;cases T j i <;> rfl

@[simp] theorem levelPaint (x : Cell) (u : Window) : level (render u x) = number x := by
  cases x <;> rfl

def rel (b : Nat) : Cell → Cell
  | num n => if n ≤ b then star n else num (n-b)
  | l => l

open Classical in
noncomputable def field (T : Canvas) (k x : Nat) : Canvas := fun j i =>
  if j < k then
    if i = 0 then num 0
    else if gate (cols T) j x (x+i) then rel (number (T j x)) (T j (x+i))
    else T j (x+i)
  else T j (x+i)

theorem relPaint (u b x) : render u (rel b x) = Field.relative b (render u x) := by
  cases x with
  | num n => by_cases e : n ≤ b <;> simp [rel,render,Field.relative,e]
  | _ => rfl

theorem paintField (T : Canvas) (u k x) : paint (field T k x) u = code (paint T u) k x := by
  funext j i
  unfold code;rw [keyPaint]
  simp only [paint,field]
  repeat' first | split | rfl | solve | rw [levelPaint,relPaint]

def line (g : Nat → Cell) (i : Nat) : Nat → Text
  | 0 => []
  | n+1 => g i :: line g (i+1) n

@[simp] theorem lengthLine (g i n) : (line g i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [line,ih]

theorem readLine (u g i n) :
    read u (line g i n) = run (fun j => render u (g j)) i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [line,run,← ih];rfl

noncomputable def cone (E : Layout) (T : Canvas) (h x : Nat) :=
  line (fun i => field T h x (i%E.m) (i/E.m)) 0 (E.len x * E.m)

noncomputable def value (P : Site) := cone P.E P.T 0 P.r

noncomputable def note (E : Layout) (T : Canvas) (h x : Nat) : Token :=
  ⟨short (cone E T h x),shortNormal _⟩

theorem paintCone (u E T h x) :
    read u (cone E T h x) = (view E (paint T u)).cone h x := by
  change _ = ribbon (code (paint T u) h x) E.m (E.len x)
  rw [← paintField];exact readLine _ _ _ _

theorem paintValue (u P) : read u (value P) = body P.E (paint P.T u) P.r :=
  paintCone _ _ _ _ _

theorem paintNote (E T h x) :
    Ev fun u => read u (note E T h x).val = Link.short (view E (paint T u)) h x := by
  apply (mapShort (cone E T h x)).mono;intro u p
  rw [paintCone] at p;exact p

theorem noteSize (E T h x) : (note E T h x).val.length ≤ E.len x * E.m := by
  have f (l : Text) (i) : (clip base i l).length ≤ l.length := by
    induction l generalizing i with
    | nil => exact Nat.le_refl _
    | cons a l ih =>
      rw [clip];split
      · simp
      simp only [List.length_cons];exact Nat.succ_le_succ (ih _)
  have q := f (cone E T h x) 0
  rw [show (cone E T h x).length = _ from lengthLine _ _ _] at q
  exact q

@[simp] theorem valueSize (P : Site) : (value P).length = P.E.len P.r * P.E.m :=
  lengthLine _ _ _

def raised (s : Stamp) (b : Nat) : Cell → Cell
  | num n => if n ≤ b then tag s n else num (n-b)
  | c => c

open Classical in
noncomputable def advance (T : Canvas) (h r : Nat) (s : Stamp) : Canvas := fun j z =>
  if j = h then
    if z = r then num 0
    else if gate (cols T) h r z then raised s (number (T h r)) (T h z)
    else T h z
  else T j z

theorem paintRaise (u s b c) :
    render u (raised s b c) = Field.shift (pos u s) b (render u c) := by
  cases c with
  | num n => by_cases e : n ≤ b <;> simp [raised,render,Field.shift,e]
  | _ => rfl

theorem paintAdvance (T u h r s) :
    paint (advance T h r s) u = move (paint T u) h r (pos u s) := by
  funext j z;unfold move;rw [keyPaint];unfold paint advance
  repeat' first | split | rfl | solve | rw [levelPaint,paintRaise]

def expose : Cell → Cell
  | tag _ n => num n
  | l => l

open Classical in
noncomputable def clear (T : Canvas) (a : Mask Nat) : Canvas :=
  fun j x => if a x j then expose (T j x) else T j x

theorem paintClear (T u a) : paint (clear T a) u = unveil (paint T u) a := by
  funext j x;simp only [paint,clear,unveil]
  split
  · cases T j x <;> rfl
  rfl

noncomputable def original (M : Rows) : Canvas := fun j i => num (M j i)

theorem paintOriginal (M u) : paint (original M) u = encode M := rfl

#print axioms paintCone
#print axioms paintAdvance
#print axioms paintNote
end IHMS2.Real
