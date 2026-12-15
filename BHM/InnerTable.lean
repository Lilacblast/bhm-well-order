import BHM.ExtraMatches

namespace IHMS2.Copies
open Columns Spine Field Letter
variable {M N Y : Rows} {a b c d h i j k m n p q r s t u v w x y z : Nat} {A B C D : Codes}

theorem movesSelf (j r) : Moves j j r r := .inr ⟨rfl,Nat.le_refl _⟩

theorem IsSent.root (l : r ≤ u) (j d : Nat) : sent j j r d u = u+d :=
  Moves.sentEq (by unfold Moves;omega) _

theorem IsSent.left (t : sent h j r d u < r+d) : sent h j r d u = u ∧ u ≤ r := by
  by_cases a : Moves h j r u
  · rw [a.sentEq] at t;have := a.ge;omega
  exact ⟨stays a _,staysLe a⟩

namespace Repeat
variable (rep : Repeat M h r d s)
include rep

theorem carried (rx : r < x) (old : Site M j q x) :
    Mate M j (sent h j r d u) (sent h j r d q) ↔ Mate M j u q := by
  have m := (rep.sendSite rx old).near.1
  constructor
  · intro n
    exact ((rep.ins.sentMatch rx).mp (n.join m)).narrow old.near.1 (sentLe.mp n.le)
  intro n
  exact ((rep.ins.sentMatch rx).mpr (n.join old.near.1)).narrow m (sentLe.mpr n.le)

theorem divide (rx : r < x) (old : Site M j q x)
    (m : Mate M j u (sent h j r d q)) :
    (∃ z, Mate M j z q ∧ u = sent h j r d z) ∨
    (j = h ∧ r ≤ u ∧ Mate M h u s ∧ Mate M h r q) := by
  have site := rep.sendSite rx old
  rcases rep.classifyPosition rx (m.join site.near.1) with ⟨z,f,e⟩|⟨eq,ru,us,rm⟩
  · subst u;exact .inl ⟨z,(rep.carried rx old).mp m,rfl⟩
  subst j
  exact .inr ⟨rfl,ru,us,rm.narrow old.near.1 (old.near.2.2 r rm rx)⟩

theorem seamTable (rx : r < x) (old : Site M h q x) (rm : Mate M h r q) :
    Mate M h s (sent h h r d q) := by
  have t := (rep.carried rx old).mpr rm
  rw [(movesSelf _ _).sentEq] at t
  exact rep.site.near.1.join t

theorem lastExtra (pos : 0 < h) (ru : r ≤ u) (m : Mate M h u s) :
    ¬Loses (trace M h u) (trace M h s) := by
  rcases Nat.lt_or_eq_of_le m.le with l|l
  · exact noChain (rep.main.pass pos u m ru l) (fun t => rep.site.below.asym t)
  subst u;exact Loses.irrefl _

theorem preceding (rx : r < x) (old : Site M j q x) (pos : 0 < j)
    (e : Choice M j q A a)
    (f : Choice M j (sent h j r d q) (liftCode r d A) b)
    (before : b < sent h j r d a) :
    a = r ∧ b = r ∧ j = h := by
  have exclude (z) (m : Mate M j z q) (t : z < a) (l : b ≤ sent h j r d z) : False := by
    obtain ⟨v,n,k,u,w⟩ := e.cut pos z m t
    exact f.pass pos _ ((rep.carried rx old).mpr n) (Nat.le_trans l (sentLe.mpr k))
      (sentLt.mpr (Nat.lt_of_lt_of_le u e.mem.le)) ((sentLoss rep.ins).mpr w)
  rcases rep.divide rx old f.mem with ⟨z,m,zEq⟩|⟨eq,rb,bs,rm⟩
  · subst b;exact False.elim (exclude z m (sentLt.mp before) (Nat.le_refl _))
  subst j
  have bp := Nat.lt_of_le_of_lt bs.le rep.site.near.2.1
  have hi : a ≤ r := by
    apply Nat.le_of_not_gt;intro l
    exact exclude r rm l (by rw [(movesSelf _ _).sentEq];omega)
  have ar : a = r := by
    rcases Nat.lt_or_eq_of_le hi with q|q
    · rw [stays (staysOf q)] at before;omega
    exact q
  refine ⟨ar,Nat.le_antisymm (Nat.le_of_not_gt fun l => ?_) rb,rfl⟩
  have bs' := rep.seamTable rx old rm
  have n := f.pass pos s bs' bs.le (by
    rw [IsSent.root rm.le];have := rep.site.near.2.1;have := rm.le;omega)
  obtain ⟨v,m,k,w,t⟩ := f.cut pos r (rep.main.mem.join bs') l
  have mid := m.narrow bs' (Nat.le_trans (Nat.le_of_lt w) bs.le)
  exact n (t.left (fun z => (rep.lastExtra pos k mid) z))

theorem following (rx : r < x) (old : Site M j q x) (pos : 0 < j)
    (e : Choice M j q A a)
    (f : Choice M j (sent h j r d q) (liftCode r d A) b)
    (after : sent h j r d a < b) :
    j = h ∧ a < r ∧ Mate M h r q ∧ Loses (trace M h s) (liftCode r d A) := by
  obtain ⟨v,n,k,l,z⟩ := f.cut pos _ ((rep.carried rx old).mpr e.mem) after
  rcases rep.divide rx old n with ⟨u,m,eq⟩|⟨eq,rv,vs,rq⟩
  · subst v
    have t := Nat.lt_of_lt_of_le l f.mem.le
    exact False.elim (e.pass pos u m (sentLe.mp k) (sentLt.mp t) ((sentLoss rep.ins).mp z))
  subst j
  have vp := Nat.lt_of_le_of_lt vs.le rep.site.near.2.1
  have ar : a < r := by
    apply Nat.lt_of_not_ge;intro t
    rw [IsSent.root t] at k;omega
  exact ⟨rfl,ar,rq,z.left (rep.lastExtra pos rv vs)⟩

theorem sandwich (pos : 0 < h) (e : Choice M h q A a) (ar : a < r) (rq : Mate M h r q) :
    Loses (liftCode r d A) (bar M h s (r+d)) := by
  obtain ⟨v,t,w,l,z⟩ := rep.main.cut pos a ((e.mem.narrow rq (Nat.le_of_lt ar)).join rep.main.mem) ar
  have vr := t.narrow rep.main.mem (Nat.le_of_lt l)
  have pass := e.pass pos v (vr.join rq) w (Nat.lt_of_lt_of_le l rq.le)
  apply z.left
  rw [← fixedTrace (h:=h) M d (Nat.le_of_lt l),liftSign]
  exact pass

#print axioms carried
#print axioms divide
#print axioms preceding
#print axioms following
#print axioms sandwich
end Repeat
end IHMS2.Copies
