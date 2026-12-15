import BHM.InnerBarrier

namespace IHMS2.Copies
open Columns Spine Field Letter
variable {M N Y : Rows} {a b c d h i j k m n p q r s t u v w x y z : Nat} {A B C D : Codes}

theorem Repeat.innerRoot (rep : Repeat M h r d s) (rx : r < x) (old : Site M j q x)
    (e : Choice M j q (bar M j q x) a)
    (f : Choice M j (sent h j r d q) (liftCode r d (bar M j q x)) b)
    (ih : ∀ i, i < x+d → GoodAt M i) :
    trace M j b = trace M j (sent h j r d a) := by
  by_cases z : j = 0
  · rw [f.base z,e.base z]
  have pos := Nat.pos_of_ne_zero z
  rcases Nat.lt_trichotomy b (sent h j r d a) with l|l|l
  · obtain ⟨ar,br,jh⟩ := rep.preceding rx old pos e f l
    rw [ar,br,jh,(movesSelf _ _).sentEq,rep.ins.traceBase (Nat.le_refl _)]
  · rw [l]
  obtain ⟨jh,ar,rq,hit⟩ := rep.following rx old pos e f l
  subst j
  exact False.elim (rep.collision rx old pos e ar rq ih hit)

theorem Repeat.step (rep : Repeat M h r d s) (rx : r < x)
    (ih : ∀ i, i < x+d → GoodAt M i) : GoodAt M (x+d) := by
  intro j t site b chosen
  obtain ⟨q,old,eq⟩ := rep.pullSite rx site
  subst t
  by_cases mv : Moves h j r q
  · obtain ⟨a,e⟩ := choiceExists M j q (bar M j q x)
    have barEq : bar M j (sent h j r d q) (x+d) = liftCode r d (bar M j q x) := by
      rw [mv.sentEq,rep.ins.shiftBar mv]
    rw [barEq] at chosen
    rw [rep.innerRoot rx old e chosen ih,rep.ins.shiftTrace (movesOf rx),sentLoss rep.ins]
    exact ih x (Nat.lt_add_of_pos_right rep.ins.pos) j q old a e
  rw [stays mv] at site chosen
  exact rep.outer rx (staysLe mv) old site chosen ih

theorem Repeat.above (rep : Repeat M h r d s) (l : h < j)
    (site : Site M j q (r+d)) (ch : Choice M j q (bar M j q (r+d)) b)
    (ih : ∀ i, i < r+d → GoodAt M i) :
    ¬Loses (trace M j b) (trace M j (r+d)) := by
  have same : past M j (r+d) = past M j r := by
    cases j with
    | zero => omega
    | succ j => exact sharedPast (rep.ins.highDad (by omega : h ≤ j))
  have f (u : Nat) : (Mate M j u (r+d) ∧ u < r+d) ↔ (Mate M j u r ∧ u < r) := by
    have eq := rep.ins.highDad (Nat.le_of_lt l)
    have a : (u ∈ path M j (r+d) ∧ u < r+d) ↔ (u ∈ path M j r ∧ u < r) := by
      rw [← pastMem,← pastMem,same]
    constructor
    · rintro ⟨m,lt⟩
      have p := a.mp ⟨m.chain.1,lt⟩
      exact ⟨⟨⟨p.1,m.chain.2.trans eq⟩⟩,p.2⟩
    rintro ⟨m,lt⟩
    have p := a.mpr ⟨m.chain.1,lt⟩
    exact ⟨⟨⟨p.1,m.chain.2.trans eq.symm⟩⟩,p.2⟩
  obtain ⟨m,lt⟩ := (f q).mp ⟨site.near.1,site.near.2.1⟩
  have old : Site M j q r := by
    refine ⟨⟨m,lt,?_⟩⟩
    intro u mu lu
    have z := (f u).mpr ⟨mu,lu⟩
    exact site.near.2.2 u z.1 z.2
  have pos := rep.ins.pos
  rw [rep.ins.traceBase (Nat.le_of_lt l)]
  obtain ⟨n,t⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
  rw [t] at old site ch ⊢
  refine weakerBar old (fun y => site.below.asym y) ?_ ch (fun _ v => ih _ (by omega))
  rw [barAdd, Nat.add_assoc q n d,barAdd]
  exact fun y => (gateShort (ptrOfPair old.near.1.chain (Nat.le_refl _))
    (by omega) (by omega : n < n+d)).asym y

#print axioms Repeat.step
#print axioms Repeat.above
end IHMS2.Copies
