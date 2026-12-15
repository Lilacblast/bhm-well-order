import BHM.EarlierRoot

namespace IHMS2.Copies
open Columns Spine Field Letter
variable {M N Y : Rows} {b c d h i j k m n p q r s t u v w x y z : Nat} {A B C D : Codes}

theorem sentLoss (e : Insert M M r d h) :
    Loses (trace M j (sent h j r d u)) (liftCode r d A) ↔ Loses (trace M j u) A := by
  have eq : trace M j (sent h j r d u) = liftCode r d (trace M j u) := by
    by_cases move : Moves h j r u
    · rw [move.sentEq,e.shiftTrace move]
    rw [stays move,fixedTrace _ _ (staysLe move)]
  rw [eq,liftSign]

namespace Insert
variable (a : Insert M M r d h)
include a

theorem oldDad (rx : r < x) (ur : u ≤ r) :
    dad M j u = dad M j (x+d) ↔ dad M j u = dad M j x := by
  have eq : (dad M j u).map (jump r d) = dad M j u := by
    cases t : dad M j u with
    | none => rfl
    | some v => simp [jump,Nat.lt_of_lt_of_le (dadPath t).2 ur]
  rw [a.father rx]
  exact ⟨fun l => optJumpInj (eq.trans l), fun l => by rw [← l,eq]⟩

theorem staysMatch (rx : r < x) (e : ¬Moves h j r u) :
    Mate M j u (x+d) ↔ Mate M j u x := by
  have ur := staysLe e
  have route : u ∈ path M j (x+d) ↔ u ∈ path M j x := by
    rcases Nat.lt_or_eq_of_le ur with t|t
    · exact a.outside (Nat.le_of_lt rx) t _
    subst u
    have low : j < h := by unfold Moves at e;omega
    rw [a.middle (Nat.le_of_lt rx) (Nat.le_refl _) (Nat.lt_add_of_pos_right a.pos)]
    exact ⟨fun t => t.2.2,fun t => ⟨Nat.le_of_lt low,priorRows a.link (Nat.le_of_lt low),t⟩⟩
  exact ⟨fun t => ⟨⟨route.mp t.chain.1,(a.oldDad rx ur).mp t.chain.2⟩⟩,
    fun t => ⟨⟨route.mpr t.chain.1,(a.oldDad rx ur).mpr t.chain.2⟩⟩⟩

theorem projected (b : r < y) (xr : r ≤ x) (pair : ChainPair M j (x+d) (y+d)) :
    (x = r → h ≤ j) ∧ ChainPair M j x y := by
  have f := a.father b j
  have high (e : x = r) : h ≤ j := by
    subst x
    apply Nat.le_of_not_gt;intro l
    have m : r ∈ past M (j+1) (r+d) :=
      pastMem.mpr ⟨priorRows a.link l,Nat.lt_add_of_pos_right a.pos⟩
    have e2 := pair.2.trans f
    cases z : dad M j y with
    | none =>
      rw [z] at e2
      rw [nonePast.mp e2] at m;contradiction
    | some u =>
      rw [z] at e2
      have t := dadLast (x:=jump r d u) e2 m
      have q := (dadPath (s:=jump r d u) e2).2
      unfold jump at t q;split at t <;> rename_i test <;> simp [test] at q <;> omega
  refine ⟨high,(a.inner xr j).mp pair.1,optJumpInj (r:=r) (d:=d) ?_⟩
  rw [← f,← pair.2]
  rcases Nat.lt_or_eq_of_le xr with l|l
  · exact (a.father l j).symm
  subst x
  rw [a.highDad (high rfl)]
  cases e : dad M j r with
  | none => rfl
  | some z => simp [jump,(dadPath e).2]

theorem movesDad (b : Moves h j r u) :
    dad M j (u+d) = (dad M j u).map (jump r d) := by
  rcases b with l|⟨rfl,v⟩
  · exact a.father l _
  rw [a.highDad v]
  cases t : dad M j r with
  | none => rfl
  | some z => simp [jump,(dadPath t).2]

theorem movesMatch (rx : r < x) (b : Moves h j r u) :
    Mate M j (u+d) (x+d) ↔ Mate M j u x := by
  refine ⟨fun t => ⟨(a.projected rx b.ge t.chain).2⟩,?_⟩
  intro t
  refine ⟨⟨(a.inner b.ge _).mpr t.chain.1,?_⟩⟩
  rw [a.movesDad b,a.father rx,t.chain.2]

theorem sentMatch (rx : r < x) :
    Mate M j (sent h j r d u) (x+d) ↔ Mate M j u x := by
  by_cases b : Moves h j r u
  · rw [b.sentEq];exact a.movesMatch rx b
  rw [stays b];exact a.staysMatch rx b

#print axioms sentMatch
end Insert
end IHMS2.Copies
