import IHMS2.WordScale
import IHMS2.FiniteSlots
import IHMS2.ProjectionLink

namespace IHMS2.Real
open Supply

inductive Cell where
  | tag (s : Stamp) (payload : Nat)
  | star (n : Nat)
  | num (n : Nat)

open Cell

def earlierCell : Cell → Cell → Prop
  | tag s n, tag t m => earlier s t ∨ s = t ∧ n < m
  | tag .., _ => True
  | star i, star j => i < j
  | star _, num _ => True
  | num i, num j => i < j
  | _, _ => False

noncomputable def render (u : Window) : Cell → Field.Letter
  | tag s n => .tag (pos u s) n
  | star n => .star n
  | num n => .num n

theorem renderLt (x y) :
    Ev fun u => Field.lt (render u x) (render u y) ↔ earlierCell x y := by
  cases x <;> cases y <;> try exact Ev.of fun _ => Iff.rfl
  case tag.tag s n t m =>
    exact (Ev.see s).combine (Ev.see t) fun u a b => by
      simp only [render,Field.lt,earlierCell,posIff a b,posEq a b]

theorem renderEq (x y) :
    Ev fun u => render u x = render u y ↔ x = y := by
  cases x <;> cases y <;> try solve | apply Ev.of;intro u;simp [render]
  case tag.tag s n t m =>
    exact (Ev.see s).combine (Ev.see t) fun u a b => by simp [render,posEq a b]

def alphabet : Strict Cell where
  lt := earlierCell
  irr := by
    intro x e
    obtain ⟨u,a⟩ := (renderLt x x).get
    exact Field.apart _ _ (a.mpr e) rfl
  tr := by
    intro x y z l r
    obtain ⟨u,⟨p,q⟩,k⟩ := (((renderLt x y).both (renderLt y z)).both (renderLt x z)).get
    exact k.mp (Field.tr (p.mpr l) (q.mpr r))
  total := by
    intro x y
    obtain ⟨u,⟨p,q⟩,k⟩ := (((renderLt x y).both (renderLt y x)).both (renderEq x y)).get
    exact (Field.total (render u x) (render u y)).imp k.mp (Or.imp p.mp q.mp)

theorem accTag (s : Stamp) (n : Nat) : Acc earlierCell (tag s n) := by
  induction s using wfStamp.induction generalizing n with
  | h s ih =>
    induction n using Nat.strongRecOn with
    | ind n h =>
      constructor;intro y p
      cases y with
      | tag t m =>
        rcases p with l|⟨rfl,l⟩
        · exact ih _ l m
        exact h m l
      | _ => contradiction

theorem accStar (n : Nat) : Acc earlierCell (star n) := by
  induction n using Nat.strongRecOn with
  | ind n h =>
    constructor;intro y p
    cases y with
    | tag => exact accTag _ _
    | star m => exact h m p
    | num => contradiction

theorem wf : WellFounded alphabet.lt := by
  constructor;intro x
  change Acc earlierCell x
  cases x with
  | tag => exact accTag _ _
  | star => exact accStar _
  | num n =>
    induction n using Nat.strongRecOn with
    | ind n h =>
      constructor;intro y p
      cases y with
      | tag => exact accTag _ _
      | star => exact accStar _
      | num m => exact h m p

abbrev Text := List Cell
abbrev side := alphabet.words
noncomputable def read (u : Window) (x : Text) := x.map (render u)

theorem reading (x y : Text) : Ev fun u =>
    (Field.Lex (read u x) (read u y) ↔ side.lt x y) ∧
    (read u x = read u y ↔ x = y) := by
  induction x generalizing y with
  | nil =>
    cases y <;> apply Ev.of <;> intro u <;> simp [side,Strict.words,Strict.lex,Field.Lex,read]
  | cons x xs ih =>
    cases y with
    | nil => exact Ev.of fun u => by simp [side,Strict.words,Strict.lex,Field.Lex,read]
    | cons y ys =>
      apply ((renderLt x y).both (renderEq x y)).combine (ih ys)
      intro u p d
      change (Field.Lex (render u x :: read u xs) (render u y :: read u ys) ↔
        alphabet.lex (x::xs) (y::ys)) ∧ _
      rw [Field.Lex,Strict.lex,p.1,p.2,d.1]
      refine ⟨Iff.rfl,?_⟩
      change render u x :: read u xs = render u y :: read u ys ↔ x::xs = y::ys
      rw [List.cons.injEq,List.cons.injEq,p.2,d.2]

#print axioms wf
#print axioms reading
theorem weakRead (x y : Text) : Ev fun u =>
    Field.weak (read u x) (read u y) ↔ side.le x y :=
  (reading x y).mono fun _ w => or_congr w.2 w.1

theorem small (n : Nat) : Well side.le (fun x => x.length ≤ n) :=
  alphabet.bounded wf n

def Plain (x : Cell) := match x with
  | star _ => False
  | _ => True

theorem plainRead {x : Cell} (u : Window) : Field.raw (render u x) ↔ Plain x := by
  cases x <;> exact Iff.rfl

def cutCell (a : Option Rank) : Cell → Prop
  | star _ => True
  | tag s _ => match a with
    | some b => pre b s.1
    | none => False
  | _ => False

open Classical in
noncomputable def clip (a : Nat → Option Rank) (i : Nat) : Text → Text
  | [] => []
  | x::xs => if cutCell (a i) x then [star 0] else x::clip a (i+1) xs

def base : Nat → Option Rank := fun _ => none
noncomputable def short (x : Text) := clip base 0 x
def normal (x : Text) := short x = x
def schedule (m h : Nat) (a : Rank) (i : Nat) := if i%m < h then some a else none
noncomputable def cut (m h : Nat) (a : Rank) := clip (schedule m h a) 0

theorem hitIff (a : Option Rank) (x : Cell) :
    Ev fun u => Field.hit (a.map (floor u)) (render u x) = true ↔ cutCell a x := by
  cases x with
  | tag s n =>
    apply (Ev.see s).mono;intro u p
    cases a <;> simp [Field.hit,render,cutCell,posCut p]
  | _ => exact Ev.of fun u => by cases a <;> simp [Field.hit,render,cutCell]

theorem mapClip (a : Nat → Option Rank) (i : Nat) (x : Text) :
    Ev fun u => read u (clip a i x) =
      Field.clip (fun j => (a j).map (floor u)) i (read u x) := by
  induction x generalizing i with
  | nil => exact Ev.of fun _ => rfl
  | cons x xs ih =>
    apply (hitIff (a i) x).combine (ih (i+1))
    intro u d g
    change read u (clip a i (x::xs)) =
      Field.clip _ i (render u x :: read u xs)
    rw [clip,Field.clip]
    by_cases k : cutCell (a i) x
    · rw [if_pos k,if_pos (d.mpr k)];rfl
    rw [if_neg k,if_neg (mt d.mp k),← g];rfl

theorem mapShort (x : Text) :
    Ev fun u => read u (short x) = Field.clip Field.base 0 (read u x) := mapClip base 0 x

theorem mapCut (m h) (a : Rank) (x : Text) :
    Ev fun u => read u (cut m h a x) = Link.cut m h (floor u a) (read u x) := by
  apply (mapClip (schedule m h a) 0 x).mono;intro u e
  have d : (fun j => (schedule m h a j).map (floor u)) = Link.schedule m h (floor u a) := by
    funext j;unfold schedule Link.schedule;split <;> rfl
  rw [d] at e;exact e

#print axioms mapCut
theorem cutNormal (m h) (a : Rank) (x : Text) : normal (cut m h a x) := by
  let y := cut m h a x
  obtain ⟨u,⟨d,g⟩,p⟩ := (((reading (short y) y).both (mapShort y)).both (mapCut m h a x)).get
  apply d.2.mp;rw [g,show read u y = _ from p];exact Field.clippedWord _ _

theorem shortNormal (x : Text) : normal (short x) := by
  obtain ⟨u,⟨d,g⟩,p⟩ := (((reading (short (short x)) (short x)).both
    (mapShort (short x))).both (mapShort x)).get
  apply d.2.mp;rw [g,p];exact Field.clippedWord _ _

theorem cutMono {x y : Text} (d : side.le x y) (m h) (a : Rank) :
    side.le (cut m h a x) (cut m h a y) := by
  obtain ⟨u,⟨p,q⟩,f,g⟩ :=
    (((weakRead x y).both (weakRead (cut m h a x) (cut m h a y))).both
      ((mapCut m h a x).both (mapCut m h a y))).get
  apply q.mp;rw [f,g];exact Field.clipMono _ _ (p.mpr d)

theorem cutUp {x : Text} (d : normal x) (m h) (a : Rank) : side.le x (cut m h a x) := by
  obtain ⟨u,⟨p,f⟩,g⟩ := (((weakRead x (cut m h a x)).both (mapCut m h a x)).both
    (mapShort x)).get
  apply p.mp;rw [f];apply Field.extensive
  rw [show short x = x from d] at g
  exact g.symm

abbrev Token := Subtype normal

def scale : Scale Token where
  le x y := side.le x.val y.val
  total x y := side.scale.total x.val y.val
  trans := fun _ _ _ a b => side.scale.trans a b

noncomputable def truncate (m h : Nat) (a : Rank) (x : Token) : Token :=
  ⟨cut m h a x.val,cutNormal _ _ _ _⟩

theorem restoration (m h) (a : Rank) : scale.Restore (truncate m h a) :=
  ⟨fun _ _ q => cutMono q _ _ _,fun x => cutUp x.property _ _ _⟩

theorem separate {x y : Text} (p : ∀ c ∈ y, Plain c) :
    (side.lt (short x) y ↔ side.lt x y) ∧ (side.lt y (short x) ↔ side.lt y x) := by
  obtain ⟨u,⟨⟨a,b⟩,c,d⟩,e⟩ := ((((reading (short x) y).both (reading y (short x))).both
    ((reading x y).both (reading y x))).both (mapShort x)).get
  rw [← a.1,← b.1,← c.1,← d.1,e]
  apply Field.separator;intro z k
  obtain ⟨w,f,rfl⟩ := List.mem_map.mp k
  exact (plainRead u).mpr (p w f)

#print axioms restoration
#print axioms separate
end IHMS2.Real
