import BHM.FullProgram
namespace IHMS2.Copies
open Columns Spine Field Letter
variable {M N Y : Rows} {a b c d h i j k m n p q r s t u v w x y z : Nat}

/-- The ordinary-root system preserves the stronger comparison with *every*
    earlier mate, including those whose higher entries differ. -/
def PlainAt (M : Rows) (x : Nat) :=
  ∀ j u, Mate M j u x → ¬Loses (trace M j u) (trace M j x)

structure Plain (M : Rows) : Prop where
  valid : ∀ x, Solid M x
  all : ∀ x, PlainAt M x

theorem Ahead.plain (o : Ahead M N p h) (l : BeforeCell x j p h)
    (g : Solid M p) (v : Solid N p) (ltp : N h p < M h p)
    (old : PlainAt M x) (m : Mate N j r x) :
    ¬Loses (Copies.trace N j r) (Copies.trace N j x) := by
  rcases Nat.eq_or_lt_of_le m.le with e|rx
  · subst r;exact Loses.irrefl _
  have f := old j r ((o.mate l).mpr m)
  have xp : x ≤ p := by unfold BeforeCell at l;omega
  have step : LossAt (Copies.trace N j x) (Copies.trace M j x) (p-x) h := by
    have nz : ¬(p-x = 0 ∧ h < j) := by unfold BeforeCell at l;omega
    refine ⟨⟨fun _ t => traceEq o.flip.1 (by omega),?_⟩,?_⟩
    · intro k a
      simp [Copies.trace,ptr,Nat.add_sub_of_le xp,o.dad a]
    simp only [Copies.trace,if_neg nz,Nat.add_sub_of_le xp]
    exact (edgeSign _ _ _).2.mpr ((o.flip.ptrSign (v.canon h) (g.canon h)).2.mpr ltp)
  have down : Loses (Copies.trace N j x) (Copies.trace M j x) := ⟨_,_,step⟩
  have same : EarlierCode (Copies.trace N j r) (Copies.trace M j r) (p-x+1) 0 :=
    ⟨fun _ t => traceEq o.flip.1 (by omega),fun _ a => by omega⟩
  intro bad
  have a := sandwichPrefix (fun d => bad.asym d) (noChain f (fun d => down.asym d)) same
  have b := sandwichPrefix (fun d => (bad.trans down).asym d) f same
  exact apart _ _ step.2 ((a.1 _ (Nat.lt_succ_self _) _).symm.trans (b.1 _ (Nat.lt_succ_self _) _))

theorem highMate (ins : Insert M M r d h) (l : h < j) (m : Mate M j v (r+d))
    (lt : v < r+d) : Mate M j v r := by
  have same : past M j (r+d) = past M j r := by
    cases j with
    | zero => omega
    | succ j => exact sharedPast (ins.highDad (by omega : h ≤ j))
  have f (u : Nat) : (Mate M j u (r+d) ∧ u < r+d) ↔ (Mate M j u r ∧ u < r) := by
    have eq := ins.highDad (Nat.le_of_lt l)
    have a : (u ∈ path M j (r+d) ∧ u < r+d) ↔ (u ∈ path M j r ∧ u < r) := by
      rw [← pastMem,← pastMem,same]
    constructor
    · rintro ⟨m,lt⟩
      have p := a.mp ⟨m.chain.1,lt⟩
      exact ⟨⟨⟨p.1,m.chain.2.trans eq⟩⟩,p.2⟩
    rintro ⟨m,lt⟩
    have p := a.mpr ⟨m.chain.1,lt⟩
    exact ⟨⟨⟨p.1,m.chain.2.trans eq.symm⟩⟩,p.2⟩
  exact ((f v).mp ⟨m,lt⟩).1

theorem Layout.plain (rep : Layout N h r d r)
    (o : Ahead M N (r+d) h) (g : Solid M (r+d)) (lt : N h (r+d) < M h (r+d))
    (old : ∀ x, PlainAt M x) (x : Nat) : PlainAt N x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro j u m
    have pos := rep.ins.pos
    rcases Nat.lt_trichotomy x (r+d) with l|l|l
    · exact o.plain (.inl l) g (rep.valid _) lt (old _) m
    · subst x
      rcases Nat.eq_or_lt_of_le m.le with e|ux
      · subst u;exact Loses.irrefl _
      rcases Nat.lt_trichotomy j h with lo|eq|hi
      · exact o.plain (.inr ⟨rfl,lo⟩) g (rep.valid _) lt (old _) m
      · subst j
        rw [rep.ins.traceBase (Nat.le_refl _)]
        exact ih r (by omega) h u (m.narrow rep.seam (rep.site.near.2.2 u m ux))
      rw [rep.ins.traceBase (Nat.le_of_lt hi)]
      exact ih r (by omega) j u (highMate rep.ins hi m ux)
    obtain ⟨y,ry,rfl⟩ : ∃ y, r < y ∧ x = y+d := ⟨x-d,by omega,by omega⟩
    rcases rep.classifyPosition ry m with ⟨z,oldM,rfl⟩|⟨rfl,ru,a,b⟩
    · rw [rep.ins.shiftTrace (movesOf ry),sentLoss rep.ins]
      exact ih y (by omega) j z oldM
    have t := Nat.le_antisymm a.le ru
    subst u
    rw [rep.ins.leftSign (Nat.le_refl _) ry]
    exact ih y (by omega) _ _ b

theorem Plain.roll (g : Plain M) (e : dad M h p = some s) : Plain (Copies.roll M h p s) := by
  have v := g.valid p
  have m := (ordinaryRoot e).1
  have sp := (dadPath e).2
  have eq := Nat.add_sub_of_le (Nat.le_of_lt sp)
  have site := rollSite v e m
  have rep : Layout (Copies.roll M h p s) h s (p-s) s :=
    ⟨rollValid v e m,rolling v e m,by rw [eq];exact site,by rw [eq];exact site.near.1⟩
  refine ⟨rep.valid,rep.plain ?_ ?_ ?_ g.all⟩
  · rw [eq];exact rolled v e m
  · rw [eq];exact v
  rw [eq,rollAt (m.candidate (v.canon h) e),if_neg (Nat.lt_irrefl _)]
  exact insideRank (dadPath e).1 (memLast _ _ _) sp

#print axioms Plain.roll
end IHMS2.Copies
