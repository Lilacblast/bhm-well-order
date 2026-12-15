import BHM.GateOrder

namespace IHMS2.Copies
open Columns Spine Field Letter
variable {M N Y : Rows} {a b c d h i j k m n p q r s t u v w x y z : Nat} {A B C D : Codes}

structure Mate (M : Rows) (h x y : Nat) : Prop where
  chain : ChainPair M h x y

theorem Mate.self (M : Rows) (h x : Nat) : Mate M h x x :=
  ⟨⟨memLast M h x,rfl⟩⟩

theorem Mate.join (m : Mate M h x y) (n : Mate M h y z) :
    Mate M h x z := ⟨⟨transit m.chain.1 n.chain.1,m.chain.2.trans n.chain.2⟩⟩

theorem Mate.narrow (m : Mate M h x z) (n : Mate M h y z) (l : x ≤ y) :
    Mate M h x y := ⟨⟨comparable m.chain.1 n.chain.1 l,m.chain.2.trans n.chain.2.symm⟩⟩

theorem Mate.between (g : Solid M p) (m : Mate M h s p)
    (n : y ∈ path M h p) (l : s ≤ y) (eq : M h y = M h p) :
    Mate M h y p := ⟨⟨n,(noDip (g.canon h) n l m.chain.2).2 eq⟩⟩

def Near (M : Rows) (h s p : Nat) :=
  Mate M h s p ∧ s < p ∧ ∀ y, Mate M h y p → y < p → y ≤ s

theorem lastMate (m : Mate M h x p) (l : x < p) : ∃ s, Near M h s p := by
  generalize g : p-x = d
  induction d using Nat.strongRecOn generalizing x with
  | ind d ih =>
    by_cases a : ∀ y, Mate M h y p → y < p → y ≤ x
    · exact ⟨x,m,l,a⟩
    apply Classical.byContradiction
    intro no
    apply a
    intro y n b
    exact Nat.le_of_not_gt (fun u => no (ih (p-y) (by omega) n b rfl))

structure Site (M : Rows) (h s p : Nat) : Prop where
  near : Near M h s p

abbrev bar (M : Rows) (h s p : Nat) := gate (trace M h s) (p-s) h

structure Choice (M : Rows) (h s : Nat) (K : Codes) (r : Nat) : Prop where
  mem : Mate M h r s
  base : h = 0 → r = s
  pass : 0 < h → ∀ u, Mate M h u s → r ≤ u → u < s → ¬Loses (trace M h u) K
  cut : 0 < h → ∀ u, Mate M h u s → u < r →
    ∃ v, Mate M h v s ∧ u ≤ v ∧ v < r ∧ Loses (trace M h v) K

def GoodAt (M : Rows) (p : Nat) :=
  ∀ h s, Site M h s p → ∀ r, Choice M h s (bar M h s p) r → ¬Loses (trace M h r) (trace M h p)

theorem Mate.le (u : Mate M h r s) : r ≤ s := pathLimit u.chain.1

theorem Choice.mono (e : Choice M h s A r) (f : Choice M h s B u)
    (l : ¬Loses B A) : r ≤ u := by
  by_cases z : h = 0
  · simp [e.base z,f.base z]
  apply Nat.le_of_not_gt;intro b
  obtain ⟨v,m,t,a,q⟩ := e.cut (by omega) u f.mem b
  exact f.pass (by omega) v m t (Nat.lt_of_lt_of_le a e.mem.le) (q.right l)

theorem Choice.unique (e : Choice M h s A r) (f : Choice M h s A u) : r = u :=
  Nat.le_antisymm (e.mono f (Loses.irrefl _)) (f.mono e (Loses.irrefl _))

theorem Site.below (u : Site M h s p) : Loses (trace M h s) (bar M h s p) := by
  have l := u.near.2.1
  apply gateStart _ (by omega)
  rw [Nat.add_sub_of_le (Nat.le_of_lt l)]
  exact ptrLe u.near.1.chain.2.symm

theorem Site.unique (a : Site M h s p) (b : Site M h t p) : s = t :=
  Nat.le_antisymm (b.near.2.2 s a.near.1 a.near.2.1) (a.near.2.2 t b.near.1 b.near.2.1)

theorem choiceExists (M : Rows) (h s) (K : Codes) : ∃ r, Choice M h s K r := by
  rcases Nat.eq_zero_or_pos h with l|l
  · exact ⟨s,Mate.self ..,fun _ => rfl,fun v => False.elim (by omega),fun v => False.elim (by omega)⟩
  let clear (r : Nat) := Mate M h r s ∧
    ∀ u, Mate M h u s → r ≤ u → u < s → ¬Loses (trace M h u) K
  have ex : ∃ r, clear r := ⟨s,Mate.self ..,fun _ _ a b => False.elim (by omega)⟩
  obtain ⟨r,⟨f,g⟩,a⟩ := leastWitness ex
  refine ⟨r,f,fun _ => by omega,fun _ => g,?_⟩
  intro _ u m lt
  apply Classical.byContradiction;intro bad
  apply Nat.not_le_of_gt lt
  apply a;refine ⟨m,?_⟩
  intro v w t b
  rcases Nat.lt_or_ge v r with z|z
  · exact fun q => bad ⟨v,w,t,z,q⟩
  exact g v w z b

structure Repeat (M : Rows) (h r d s : Nat) : Prop where
  valid : ∀ x, Solid M x
  ins : Insert M M r d h
  site : Site M h s (r+d)
  main : Choice M h s (bar M h s (r+d)) r

def Moves (h j r u : Nat) := r < u ∨ (r = u ∧ h ≤ j)

def sent (h j r d u : Nat) := if r < u ∨ (r = u ∧ h ≤ j) then u+d else u

theorem Moves.ge (e : Moves h j r u) : r ≤ u := by unfold Moves at e;omega

theorem movesOf (e : r < u) : Moves h j r u := .inl e

theorem Moves.sentEq (e : Moves h j r u) (d) : sent h j r d u = u+d := if_pos e

theorem stays (e : ¬Moves h j r u) (d) : sent h j r d u = u := if_neg e

theorem staysOf (e : u < r) : ¬Moves h j r u := by unfold Moves;omega

theorem staysLe (e : ¬Moves h j r u) : u ≤ r := by unfold Moves at e;omega

theorem sentLt : sent h j r d u < sent h j r d x ↔ u < x := by
  unfold sent;split <;> split <;> omega

theorem sentLe : sent h j r d u ≤ sent h j r d x ↔ u ≤ x := by
  rw [← Nat.not_lt,← Nat.not_lt (a:=x) (b:=u),sentLt]

theorem sentBound (h j r d u) : u ≤ sent h j r d u ∧ sent h j r d u ≤ u+d := by
  unfold sent;split <;> omega

#print axioms choiceExists
end IHMS2.Copies
