import BHM.OrdinaryCover

namespace BHM
open IHMS2 IHMS2.Columns IHMS2.Copies IHMS2.Spine
variable {M Y : Rows} {h j n p r s k w a b t : Nat} {L A : Matrix}

theorem straddle (lt : MatLT (cols M 0 w) (cols Y 0 (p+1)))
    (gt : MatLT (cols Y 0 p) (cols M 0 w)) : p < w ∧ ∃ j, First M Y p j := by
  rcases splitWords M Y (min w (p+1)) with eq|⟨i,l,j,d|d⟩
  · rcases Nat.lt_trichotomy w p with a|a|a
    · rw [Nat.min_eq_left (by omega)] at eq
      exact False.elim (matAsym gt (prefixLen a eq))
    · subst w
      rw [Nat.min_eq_left (by omega)] at eq
      rw [equalLen eq] at gt;exact False.elim (matIrrefl gt)
    rw [Nat.min_eq_right (by omega)] at eq
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt a) with e|e
    · subst w;rw [equalLen eq] at lt;exact False.elim (matIrrefl lt)
    exact False.elim (matAsym lt (prefixLen e eq.flip))
  · by_cases a : i < p
    · exact False.elim (matAsym gt (firstAt d (by omega) a))
    obtain rfl : i = p := by omega
    exact ⟨by omega,j,d⟩
  exact False.elim (matAsym lt (firstAt d (by omega) (by omega)))

theorem jump (v : Solid Y p) (act : Active h (fun i => Y i p))
    (e : dad Y h p = some s) (pick : Pick Y h p s r)
    (a : Plain M) (d : First M Y p j) (pw : p < w) :
    ∃ k, ¬ MatLT (expansion Y h p s r k) (cols M 0 w) := by
  have high := d.2.2
  have l : j ≤ h := Nat.le_of_not_gt (fun f => by
    have b : Y j p = 0 := act.2 j f
    omega)
  have m := pick.tmp
  have u := m.candidate (v.canon h) e
  have rp := u.1
  have inc := zeroDelta (v.canon h) e m
  by_cases tight : j = h ∧ Y h p = M h p + 1
  · obtain ⟨rfl,t⟩ := tight
    exact tightCover v e m a ⟨d.1.flip,fun i b => (d.2.1 i b).symm⟩ t pw
  refine ⟨1,?_⟩
  rw [expansionOutput v e m,isOutput v e m]
  apply matAsym
  refine firstAt (j:=j) (i:=p) ⟨?_,?_,?_⟩ pw (by omega)
  · exact fun i t k => (d.1 i t k).trans (rollPre Y h p r i t k)
  · intro i b
    rw [rollAt u,if_pos (by omega)]
    exact d.2.1 i b
  rw [rollAt u]
  split
  · exact high
  next b =>
    obtain rfl : j = h := by omega
    omega

theorem zeroIndex (a : Invariant L) (l : L.length = p+1) :
    FS (some L) 0 (some (cols (rows L) 0 p)) := by
  obtain ⟨R,t⟩ := a.next l 0
  cases t with
  | pop z => exact .expand l (.pop z)
  | copy h s r b d f =>
    have z : expansion (rows L) h p s r 0 = cols (rows L) 0 p := by
      simp [expansion,cols]
    rw [← z]
    exact .expand l (.copy h s r b d f)

theorem PlainUpper (g : Plain M) (z : M n 1 = 0) (w : Nat) :
    ¬MatLT [zero,ones (n+1)] (cols M 0 w) := by
  rw [← firstTwo]
  intro lt
  rcases splitWords M (firstRows n) (min 2 w) with eq|⟨i,l,j,d|d⟩
  · by_cases a : w < 2
    · rw [Nat.min_eq_right (by omega)] at eq
      exact matAsym lt (prefixLen a eq)
    rw [Nat.min_eq_left (by omega)] at eq
    have b := eq 1 (by omega) n
    simp [firstRows,z] at b
  · exact matAsym lt (firstAt d (by omega) (by omega))
  have b := d.2.2
  by_cases t : i = 0
  · subst i;rw [(g.valid 0).initialZero j] at b;omega
  obtain rfl : i = 1 := by omega
  have c : j < n+1 := by
    apply Classical.byContradiction;intro f
    have u := d.2.1 n (by omega)
    simp [firstRows,z] at u
  have small : M j 1 ≤ 1 := by
    have a := (g.valid 1).canon j 1 (Nat.le_refl _)
    cases e : dad M j 1 with
    | none => rw [e] at a;exact Nat.le_trans (Nat.le_of_eq a) (Nat.zero_le _)
    | some y =>
      have := (dadPath e).2
      obtain rfl : y = 0 := by omega
      rw [e] at a
      simp [(g.valid 0).initialZero j] at a
      omega
  simp [firstRows,c] at b
  omega

theorem backedStandard (b : Ordinary.Backed L) : Standard (some L) := by
  obtain ⟨M,w,g,⟨n,z⟩,rfl⟩ := b
  let T := cols M 0 w
  let P (X : Option Matrix) := Standard X ∧ ¬Earlier X (some T)
  obtain ⟨X,⟨gen,nlt⟩,small⟩ := leastStandard P (fun _ a => a.1)
    ⟨none,.limit,fun d => d⟩
  have down : ∀ {k Y}, FS X k Y → X ≠ some [] → Earlier Y (some T) := by
    intro k Y edge nz
    have dec := edge.descends gen nz
    apply Classical.byContradiction;intro f
    rcases small Y ⟨.move gen edge,f⟩ with e|e
    · subst Y;exact earlierIrrefl _ dec
    exact earlierIrrefl _ (earlierTrans dec e)
  rcases earlierTri X (some T) with eq|lt|gt
  · rw [← show X = some (cols M 0 w) from eq];exact gen
  · exact False.elim (nlt lt)
  exfalso
  cases X with
  | none => exact PlainUpper g z w (down (.limit n) (by simp))
  | some A =>
    have nz : A ≠ [] := by
      intro e;subst A
      change MatLT T [] at gt
      generalize eT : T = Z at gt
      cases gt
    obtain ⟨p,l⟩ : ∃ p, A.length = p+1 := ⟨A.length-1,by
      have : 0 < A.length := by cases A <;> simp_all
      omega⟩
    have inv : Invariant A := gen.valid
    have nzero : some A ≠ some [] := by simp [nz]
    have pre : MatLT (cols (rows A) 0 p) (cols M 0 w) := down (zeroIndex inv l) nzero
    have big : MatLT (cols M 0 w) (cols (rows A) 0 (p+1)) := by rw [← l,rowsCols];exact gt
    obtain ⟨pw,j,d⟩ := straddle big pre
    obtain ⟨R,e⟩ := inv.next l 0
    cases e with
    | pop zero =>
      have f := d.2.2
      rw [zero j] at f;omega
    | copy h s r a e pick =>
      obtain ⟨N,v,o,_⟩ := inv.index l
      obtain ⟨k,bad⟩ := jump (o.solid (v.valid _)) a e pick g d pw
      exact bad (down (.expand l (.copy h s r a e pick) (k:=k)) nzero)

/-- Identity of matrices, not just an abstract comparison of order types. -/
theorem Ordinary.standard {f} (a : Ordinary.Term f L) : Standard (some L) :=
  backedStandard a.backed

def Ordinary.embed (f : Nat → Nat → Nat) (x : Subtype (Ordinary.Term f)) : BHM.Term :=
  ⟨some x.val,Ordinary.standard x.property⟩

theorem Ordinary.embedding (f : Nat → Nat → Nat) :
    (∀ x y, Ordinary.embed f x = Ordinary.embed f y → x = y) ∧
    ∀ x y, smaller (Ordinary.embed f x) (Ordinary.embed f y) ↔ MatLT x.val y.val := by
  refine ⟨fun x y e => Subtype.ext (Option.some.inj (show some x.val = some y.val from congrArg Subtype.val e)),fun _ _ => Iff.rfl⟩

#print axioms backedStandard
#print axioms Ordinary.standard
#print axioms Ordinary.embedding
end BHM
