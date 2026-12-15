import BHM.OrdinaryDomain

namespace BHM
open IHMS2 IHMS2.Columns IHMS2.Copies IHMS2.Spine IHMS2.Marked
variable {M Y : Rows} {h j n p r s k w a b t : Nat} {L A : Matrix}

theorem Indexed.solid (o : Indexed M Y p) (g : Solid M p) : Solid Y p := by
  constructor
  intro j x l
  have b := g.canon (j+1) x l
  rw [o.data _ l,o.parent l] at b
  rw [b]
  cases f : dad Y j x with
  | none => rfl
  | some v => simp [o.data _ (Nat.le_trans (Nat.le_of_lt (dadPath f).2) l)]

theorem scanMem (f : Nat → Prop) (s : Nat) (xs : List Nat) : scan f s xs ∈ s::xs := by
  induction xs generalizing s with
  | nil => exact List.mem_cons_self
  | cons x xs ih =>
    rw [scan]
    split
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (ih x)

theorem Pick.tmp (a : Pick Y h p s r) : Tmp Y h p s r := by
  obtain ⟨xs,e,rfl⟩ := a
  have m := roots_mem.mp (e.symm ▸ scanMem (fails Y h p s) s xs :
    scan (fails Y h p s) s xs ∈ roots Y h p s)
  exact ⟨m.2.2,m.1⟩

theorem expansionOutput (g : Solid Y p) (e : dad Y h p = some s)
    (m : Tmp Y h p s r) (k : Nat) :
    expansion Y h p s r k = output Y h p s r k := by
  have f (j x) : ascending Y h p s r j x ↔ Extrinsic Y h p s r j x := by
    have c (z) : z ∈ roots Y h p s ↔ Tmp Y h p s z := by
      rw [roots_mem]
      exact ⟨fun t => ⟨t.2.2,t.1⟩,fun t => ⟨t.2,(t.candidate (g.canon _) e).1,t.1⟩⟩
    simp only [ascending,Extrinsic,c]
  have d (j) : programDelta Y h p r j = if j < h then Y j p - Y j r else 0 := by
    rcases Nat.lt_trichotomy j h with l|l|l
    · simp [programDelta,l]
    · subst j;simp [programDelta,zeroDelta (g.canon _) e m]
    simp [programDelta,Nat.not_lt_of_ge (Nat.le_of_lt l),Nat.ne_of_gt l]
  have u (i) : copy Y h p s r i = getBx Y h p s r i := by
    funext j v
    unfold copy getBx
    rw [d]
    split
    next t => rw [if_pos ((f j _).mp t)]
    next t => rw [if_neg (mt (f j _).mpr t)]
  simp only [expansion,output,u]
  rfl

theorem wholeCover {R : Rows} (P : Matrix) (nz : t ≠ 0) (src : Copies.Earlier R t h)
    (pos : 0 < n) (lt : n < b)
    (gt : MatLT (cols (drop R t) 0 n) (cols (rebase R t h R) 0 b)) :
    ∃ k, Covers P R t h n k := by
  rcases splitWords (rebase R t h R) (drop R t) n with same|⟨i,l,j,d|d⟩
  · exact ⟨_,(whole nz src pos same).1.mpr (Nat.le_refl _)⟩
  · exact False.elim (matAsym gt (firstAt d (Nat.lt_trans l lt) l))
  exact ⟨_,(atDiff nz src d l).1.mpr (Nat.le_refl _)⟩

/-- At a tight first difference any physical BHM candidate suffices.
    The target has a complete ordinary certificate, not a prescribed row bound. -/
theorem tightCover (g : Solid Y p) (e : dad Y h p = some s) (m : Tmp Y h p s r)
    (a : Plain M) (o : Ahead Y M p h) (inc : Y h p = M h p + 1) (pw : p < w) :
    ∃ k, ¬MatLT (expansion Y h p s r k) (cols M 0 w) := by
  have t := zeroDelta (g.canon h) e m
  have eq : M h p = Y h r := by omega
  have d := (m.ready g e).move o eq
  have lev : SameLevel M h r p := ⟨d.link,(o.1 r d.early h).symm.trans eq.symm,d.floor⟩
  have mate : Mate M h r p := ⟨⟨d.link,lev.dadEq⟩⟩
  have ct := commonTarget (n:=w-p) (b:=w-r) (candidateOfPath d.link d.early).2
  have c : ConeLT M h (w - ·) p r := (suffixTrace (fun _ _ => a.valid _) d.early pw mate).mpr
    (fun f => a.all p h r mate f.whole)
  have l := d.early
  have du : drop (drop M r) (p-r) = drop M p := by
    funext j i;simp [drop,← Nat.add_assoc,Nat.add_sub_of_le (Nat.le_of_lt l)]
  unfold ConeLT at c
  rw [du] at ct
  have good := ct.mpr c
  rw [← du] at good
  obtain ⟨k,q⟩ := wholeCover (cols M 0 p) (by omega : p-r ≠ 0)
    (candidateOfPath d.link l).2 (by omega) (by omega) good
  refine ⟨k,?_⟩
  rw [expansionOutput g e m,programMatch (g.canon h) e m (show Unchanged Y M h p from ⟨o.1,o.2⟩),
    ← targetMatch l (Nat.le_of_lt pw)]
  exact q

#print axioms tightCover
end BHM
