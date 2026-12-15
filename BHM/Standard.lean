import BHM.ActualSelection

namespace BHM
open IHMS2 IHMS2.Columns IHMS2.Copies
variable {M Y : Rows} {a b h p n s x y r k j v w : Nat} {L R : Matrix} {X Z : Option Matrix}

inductive Next (Y : Rows) (p n : Nat) : Matrix → Prop where
  | pop (zero : ∀ j, Y j p = 0) : Next Y p n (cols Y 0 p)
  | copy (h s r : Nat) (a : Active h (fun j => Y j p)) (e : dad Y h p = some s)
      (pick : Pick Y h p s r) : Next Y p n (expansion Y h p s r n)

/-- none is Limit. The finite empty matrix is the zero term. -/
inductive FS : Option Matrix → Nat → Option Matrix → Prop where
  | limit (k : Nat) : FS none k (some [zero,ones (k+1)])
  | zero (k : Nat) : FS (some []) k (some [])
  | expand {L : Matrix} {p k : Nat} {R : Matrix} : L.length = p+1 → Next (rows L) p k R → FS (some L) k (some R)

/-- No legality, sorting, certificate or row bound is imposed on a move. -/
inductive Standard : Option Matrix → Prop where
  | limit : Standard none
  | zero : Standard (some [])
  | move {X : Option Matrix} {k : Nat} {Y : Option Matrix} : Standard X → FS X k Y → Standard Y

def Earlier : Option Matrix → Option Matrix → Prop
  | some l, some r => MatLT l r
  | none, some _ => False
  | some _, none => True
  | none, none => False


def Invariant (L : Matrix) :=
  ∃ M, Kept M ∧ number 0 L = cols M 0 L.length ∧ Columns.Finite (number 0 L)

theorem Invariant.initial (n) : Invariant [zero,ones (n+1)] := by
  have a : number 0 [zero,ones (n+1)] = [zero,ones (n+2)] := by
    have f : tag 0 zero = zero := by funext j; cases j <;> rfl
    have b : tag 1 (ones (n+1)) = ones (n+2) := by
      funext j; cases j with
      | zero => simp [tag,ones]
      | succ j => simp [tag,ones]
    simp [number,f,b]
  exact ⟨_,startKept n,a.trans (startTwo n).symm,by rw [a];exact .apex (n+1)⟩

theorem Invariant.index (g : Invariant L) (l : L.length = p+1) :
    ∃ M, Kept M ∧ Indexed M (rows L) p ∧ Columns.Finite (cols M 0 (p+1)) := by
  obtain ⟨M,v,b,c⟩ := g
  rw [l] at b
  refine ⟨M,v,indexed_of_eq ?_,b ▸ c⟩
  rw [← l,rowsCols,b,l]

theorem Invariant.move (g : Invariant L) (l : L.length = p+1)
    (t : Next (rows L) p n R) : Invariant R := by
  obtain ⟨M,v,b,c⟩ := g.index l
  cases t with
  | pop z =>
    have f := b.prefix (by omega : p ≤ p+1)
    refine ⟨M,v,by rw [colsSize];exact f,?_⟩
    rw [f]
    rw [colsEnd] at c
    exact .move c (.drop _ _)
  | copy h s r a e pick =>
    have d := (b.parent (Nat.le_refl _) _).trans e
    have u := b.pick (v.valid _) e pick
    have live : Active (h+1) (fun j => M j p) := by
      refine ⟨by dsimp only;rw [b.data _ (Nat.le_refl _)];exact a.1,?_⟩
      intro j t
      cases j with
      | zero => omega
      | succ j => dsimp only;rw [b.data _ (Nat.le_refl _)];exact a.2 j (by omega)
    have eq := b.expands (v.valid _) e u.tmp n
    refine ⟨_,v.roll d (Nat.zero_lt_succ _) live.2 u,?_,?_⟩
    · rw [eq,isOutput (v.valid _) d u.tmp]
      simp [expansion]
    rw [eq]
    exact .move c (broadStep (v.valid _) live d u n)

theorem emptyInvariant : Invariant [] := by
  have a := (Invariant.initial 0)
  obtain ⟨M,v,t,f⟩ := a
  refine ⟨M,v,rfl,?_⟩
  have b : Columns.Finite [tag 0 zero] :=
    .move f (.drop [tag 0 zero] (tag 1 (ones (0+1))))
  exact .move b (.drop [] _)

def Holds : Option Matrix → Prop
  | none => True
  | some L => Invariant L

theorem Standard.valid (m : Standard X) : Holds X := by
  induction m with
  | limit => trivial
  | zero => exact emptyInvariant
  | move _ t ih =>
    cases t with
    | limit => exact Invariant.initial _
    | zero => exact emptyInvariant
    | expand l op => exact Invariant.move ih l op

theorem generatedWell (f : Nat → Matrix) (g : ∀ i, Standard (some (f i))) :
    ¬ ∀ i j, i < j → MatLT (f j) (f i) := by
  intro bad
  refine certifiedDescent (fun i => number 0 (f i)) ?_ (fun i j l => (number_strict _ _ _).mpr (bad i j l))
  intro i
  obtain ⟨M,v,t,fin⟩ := (show Invariant _ from (g i).valid)
  exact ⟨fin,by change Columns.Certified (number 0 (f i)); rw [t]; exact v.certified _⟩

#print axioms generatedWell
end BHM
