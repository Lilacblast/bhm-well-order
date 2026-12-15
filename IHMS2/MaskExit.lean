import IHMS2.ProtectedExit
import IHMS2.ProjectionLink

namespace IHMS2.Marked
open Copies Spine Field Letter Link

variable {T U : Sheet} {x y z r s h i j v k w t : Nat} {a : Mask Nat}

def expose : Letter → Letter
  | tag _ n => num n
  | l => l

open Classical in
noncomputable def unveil (T : Sheet) (a : Mask Nat) : Sheet :=
  fun j z => if a z j then expose (T j z) else T j z

theorem zeroMask (T) : unveil T empty = T := by
  funext j z;simp [unveil,empty]

theorem unveilJoin (T) (a b : Mask Nat) : unveil T (join a b) = unveil (unveil T a) b := by
  funext j z
  by_cases e : a z j <;> by_cases f : b z j <;> simp [unveil,join,e,f]
  cases T j z <;> rfl

theorem unveilPlain (orig : plain T) : plain (unveil T a) := by
  intro j z
  unfold unveil
  split
  · have m := orig j z
    cases e : T j z <;> simp [e,expose,Field.raw] at m ⊢
  exact orig j z

theorem unveilStock (b : stocked T s) : stocked (unveil T a) s := by
  intro j z
  unfold unveil
  split
  · cases T j z <;> trivial
  exact b j z

theorem unveilLow (ok : ∀ ⦃x j⦄, a x j → i ≤ j) (lo : j < i) :
    unveil T a j z = T j z := by
  simp [unveil,show ¬ a z j from fun b => Nat.not_le_of_lt lo (ok b)]

theorem unveilPath (ok : ∀ ⦃x j⦄, a x j → i ≤ j) (lo : j ≤ i) (z) :
    path (keys (unveil T a)) j z = path (keys T) j z :=
  pathEq fun _ l _ _ => congrArg key (unveilLow ok (Nat.lt_of_lt_of_le l lo))

def zone (T : Sheet) (i w z : Nat) := w ∈ path (keys T) i z

theorem offZone (ok : Allows (zone T i w) i a) (out : ¬ zone T i w z)
    (m : v ∈ path (keys T) i z) (j) : unveil T a j v = T j v := by
  have n : ¬ a v j := fun g => out (transit (ok g).1 m)
  simp [unveil,n]

theorem outsidePath (ok : Allows (zone T i w) i a) (out : ¬ zone T i w z) (j) :
    path (keys (unveil T a)) j z = path (keys T) j z := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [path,path,ih]
    apply recordsOn
    intro x u y v
    rcases Nat.lt_or_ge j i with f|f
    · have m : ∀ ⦃x j⦄, a x j → i ≤ j := fun _ _ q => (ok q).2
      simp only [keys,unveilLow m f]
    simp only [keys,offZone ok out (priorRows u f),offZone ok out (priorRows v f)]

theorem outsideGate (ok : Allows (zone T i w) i a) (out : ¬ zone T i w z)
    (lo : i ≤ h) :
    gate (keys (unveil T a)) h r z ↔ gate (keys T) h r z := by
  unfold gate
  rw [outsidePath ok out]
  apply and_congr_right
  intro m
  have f := offZone ok out (priorRows m lo) h
  constructor
  · intro b v u l d
    have p := b v u l d
    simpa only [keys,f,offZone ok out (priorRows u lo)] using p
  intro b v u l d
  simpa only [keys,f,offZone ok out (priorRows u lo)] using b v u l d

#print axioms outsideGate

theorem content (a : Letter) (s b) : expose (shift s b a) = expose a ∨
    ∃ n, a = num n ∧ b < n := by
  cases a with
  | num n =>
    by_cases d : n ≤ b
    · exact .inl (by simp [shift,d,expose])
    exact .inr ⟨n,rfl,Nat.lt_of_not_ge d⟩
  | _ => exact .inl rfl

theorem remapExit (lt : r < w) (le : i ≤ h)
    (low : keys T i w ≤ keys T i r)
    (ok : Allows (zone T i w) i a) (mark : a w i) :
    Remap (unveil T a) (unveil (move T h r s) a) h i r s w := by
  have other (j z) (l : j ≠ h) :
      unveil (move T h r s) a j z = unveil T a j z := by simp [unveil,move,l]
  have safe : ∀ ⦃x j⦄, a x j → i ≤ j := fun _ _ q => (ok q).2
  refine ⟨⟨fun j z l => other j z (by omega),?_⟩,le,lt,other,?_⟩
  · intro j z q
    rw [unveilPath safe (Nat.le_refl _)] at q
    by_cases e : j = h
    · subst j
      have l := pathLimit q
      by_cases f : gate (keys T) h r z
      · have e : i = h := by
          apply Classical.byContradiction;intro d
          exact Nat.not_lt_of_ge low (insideRank (priorRows f.1 (show i+1 ≤ h by omega)) q lt)
        subst i
        have y : w = z := by
          apply Classical.byContradiction;intro d
          exact Nat.not_lt_of_ge low (f.2 w q lt (by omega))
        subst z
        have d : expose (shift s (level (T h r)) (T h w)) = expose (T h w) := by
          rcases content (T h w) s (level (T h r)) with c|⟨n,u,b⟩
          · exact c
          unfold keys at low
          cases c : T h r <;> simp [c,u,key,level] at low b <;> omega
        simp [unveil,move,mark,Nat.ne_of_gt lt,f,d]
      simp [unveil,move,show z ≠ r by omega,f]
    exact other _ _ e
  intro z out
  rw [unveilPath safe (Nat.le_refl _)] at out
  have f := outsideGate (r:=r) ok out le
  have no : ¬ a z h := fun b => out (ok b).1
  have nr : ¬ a r h := fun b => Nat.not_le_of_lt lt (pathLimit (ok b).1)
  by_cases g : gate (keys T) h r z
  · simp [move,g,f.mpr g,unveil,no,nr]
  simp [move,g,mt f.mp g,unveil,no,nr]

theorem unveiledMove (safe : ∀ ⦃x j⦄, a x j → h < j) :
    unveil (move T h r s) a = move (unveil T a) h r s := by
  have n : ∀ v, ¬ a v h := fun v b => Nat.lt_irrefl h (safe b)
  have low (v) : unveil T a h v = T h v := by simp [unveil,n v]
  funext j z
  by_cases e : j = h
  · subst j
    have g : gate (keys (unveil T a)) h r z ↔ gate (keys T) h r z := by
      simp only [gate,unveilPath (i:=h+1) safe (Nat.le_succ _),keys,low]
    by_cases q : gate (keys T) h r z
    · simp [move,unveil,n,q,g.mpr q]
    simp [move,unveil,n,q,mt g.mp q]
  simp [unveil,move,e]

#print axioms remapExit
#print axioms unveiledMove

end IHMS2.Marked
