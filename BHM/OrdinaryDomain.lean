import BHM.OrdinaryRoll

namespace IHMS2.Copies
open Columns Spine Field Letter
variable {M Y : Rows} {h i j n p q r s u v w x y z : Nat}

def firstRows (n : Nat) : Rows := fun j x => if j < n+1 then x else 0

theorem firstMem (l : j ≤ n+1) (b : x ≤ y) : x ∈ path (firstRows n) j y := by
  induction j with
  | zero => simp [path];omega
  | succ j ih =>
    refine rankIff.mpr ⟨ih (by omega),?_⟩
    intro z _ t
    simpa [firstRows,show j < n+1 by omega] using t

theorem firstDad (l : j < n+1) (x : Nat) :
    dad (firstRows n) j (x+1) = some x := by
  refine dadFrom (pastMem.mpr ⟨firstMem l (by omega),Nat.lt_succ_self _⟩) ?_
  intro z t
  exact Nat.le_of_lt_succ (pastMem.mp t).2

theorem firstSolid (n x) : Solid (firstRows n) x := by
  constructor
  intro j y _
  rcases Nat.lt_or_ge j (n+1) with l|l
  · cases y with
    | zero =>
      have e : firstRows n j 0 = 0 := by simp [firstRows]
      rw [dadWhenZero e];exact e
    | succ y => rw [firstDad l];simp [firstRows,l]
  have e : firstRows n j y = 0 := if_neg (Nat.not_lt_of_ge l)
  rw [dadWhenZero e];exact e

theorem firstRowsTrace (l : n+1 ≤ h) (x y : Nat) :
    trace (firstRows n) h x = trace (firstRows n) h y := by
  funext j i
  rcases Nat.lt_or_ge j (n+1) with a|a
  · cases i with
    | zero => simp [trace,Nat.lt_of_lt_of_le a l]
    | succ i =>
      simp only [trace,ptr,Nat.add_succ,firstDad a,indexOf,edge]
      simp <;> split <;> split <;> simp <;> omega
  have eq (v) : firstRows n j v = 0 := if_neg (Nat.not_lt_of_ge a)
  simp [trace,ptr,dadWhenZero (eq _),edge,indexOf]


theorem firstPlain (n) : Plain (firstRows n) := by
  refine ⟨firstSolid n,?_⟩
  intro x h q e
  rcases Nat.lt_or_ge h (n+1) with l|l
  · have b := e.chain.rank ((firstSolid n x).canon h)
    simp [firstRows,l] at b
    rw [b];exact Loses.irrefl _
  rw [firstRowsTrace l q x]
  exact Loses.irrefl _

theorem firstTwo (n) : cols (firstRows n) 0 2 = [zero,ones (n+1)] := by
  have a : (fun j => firstRows n j 0) = zero := by funext j;simp [firstRows,zero]
  change [fun j => firstRows n j 0, fun j => firstRows n j 1] = _
  rw [a];rfl

theorem Solid.initialZero (v : Solid M 0) (j) : M j 0 = 0 := by
  have t := v.canon j 0 (Nat.le_refl _)
  cases e : dad M j 0 with
  | none => rw [e] at t;exact t
  | some u => exact False.elim (Nat.not_lt_zero _ (dadPath e).2)

end IHMS2.Copies

namespace BHM.Ordinary
open IHMS2 IHMS2.Columns IHMS2.Copies IHMS2.Spine
variable {M Y : Rows} {h j n p s w a b t : Nat} {L A : Matrix}

noncomputable def cut (M : Rows) (h p s t : Nat) :=
  cols M 0 p ++ cols (blockStream M h p s s) 0 t

/-- The short and long conventions differ only in the appended length. -/
def short (k w : Nat) := k*w
def long (k w : Nat) := k*w+1

inductive Term (f : Nat → Nat → Nat) : Matrix → Prop where
  | zero : Term f []
  | top (n : Nat) : Term f [zero,ones (n+1)]
  | pop {A : Matrix} {p : Nat} (a : Term f A) (v : A.length = p+1) (z : ∀ j, rows A j p = 0) :
      Term f (cols (rows A) 0 p)
  | next {A : Matrix} {p h s : Nat} (a : Term f A) (v : A.length = p+1)
      (t : Active h (fun j => rows A j p)) (e : dad (rows A) h p = some s) (k : Nat) :
      Term f (cut (rows A) h p s (f k (p-s)))

def Backed (L : Matrix) := ∃ M w, Plain M ∧ (∃ n, M n 1 = 0) ∧ L = cols M 0 w

theorem backedIndex (b : Backed A) (v : A.length = p+1) :
    ∃ M, Plain M ∧ (∃ n, M n 1 = 0) ∧ SameUntil (rows A) M (p+1) := by
  obtain ⟨M,w,g,n,rfl⟩ := b
  rw [colsSize] at v
  subst w
  exact ⟨_,g,n,fun _ i j => colsRead _ i j⟩

theorem cutMatch (o : SameUntil Y M (p+1)) (g : Plain M)
    (e : dad Y h p = some s) (t : Nat) :
    cut Y h p s t = cols (roll M h p s) 0 (p+t) := by
  have v := o.flip.solid (Nat.lt_succ_self p) (g.valid p)
  have eq : Unchanged Y M h p := ⟨fun _ l => o _ (by omega),fun _ _ => o p (by omega) _⟩
  have sp := (dadPath e).2
  have u : blockStream Y h p s s = drop (roll M h p s) p := by
    rw [blockMatch (v.canon h) e (ordinaryRoot e).1 eq,← rollDrop]
    funext j i
    simp [drop,← Nat.add_assoc,Nat.add_sub_of_le (Nat.le_of_lt sp)]
  rw [cut,colsAdd (roll M h p s) 0 p t,Nat.zero_add,u,equalLen eq.pre,equalLen (rollPre M h p s)]
  simp [cols,drop]

theorem Term.backed {f} (a : Term f L) : Backed L := by
  induction a with
  | zero => exact ⟨_,0,firstPlain 0,⟨1,rfl⟩,rfl⟩
  | top n => exact ⟨_,2,firstPlain n,⟨n+1,if_neg (Nat.lt_irrefl _)⟩,(firstTwo n).symm⟩
  | @pop A p _ v _ ih =>
    obtain ⟨M,g,b,o⟩ := backedIndex ih v
    exact ⟨_,p,g,b,equalLen (fun _ l => o _ (by omega))⟩
  | @next A p h s _ v _ e k ih =>
    obtain ⟨M,g,b,o⟩ := backedIndex ih v
    have z := (o.dadEq (Nat.lt_succ_self p) h).symm.trans e
    refine ⟨_,_,g.roll z,?_,cutMatch o g e _⟩
    have sp := (dadPath e).2
    by_cases l : 1 < p
    · obtain ⟨n,b⟩ := b
      exact ⟨n,((rollPre M h p s) 1 l n).symm.trans b⟩
    obtain rfl : p = 1 := by omega
    obtain rfl : s = 0 := by omega
    refine ⟨h,?_⟩
    rw [rollAt ((ordinaryRoot z).1.candidate ((g.valid 1).canon h) z),if_neg (Nat.lt_irrefl _)]
    exact (g.valid 0).initialZero h

#print axioms Term.backed
end BHM.Ordinary
