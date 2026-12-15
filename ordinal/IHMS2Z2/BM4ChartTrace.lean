import IHMS2Z2.BM4ChartLeastWalk

namespace IHMS2.Internal.Chart

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4
open DiagramFormula (N S NT ST)
open Z2BM4.DiagramColumns (Num Real member column below pair zero succ)
open Z2BM4.DiagramPairing (below_trans below_irrefl below_trichotomy)
variable {M : Structure.{0,0,0,0} sig} {B F G : SortContext sig} {s t : sig.SortSymbol}

open OrdinalChart (Code IsWellOrder InitialIso Below)
open OrdinalTypes (Label OrdType typeOf)
variable {hM : Theory.Models M Z2}

variable {a b c d e f x y z u v w : OrdType hM}

open OP Machine
variable {X : Real M}

namespace Inner

variable {i j k : OrdType hM → OrdType hM} {f g : OrdType hM → Num M}
variable {p r : OrdType hM → Prop}

variable {U V W : OrdType hM → SetOf hM X}

variable {R S T : SetOf hM X}

variable {L : Num M → SetOf hM X → SetOf hM X → Prop}
variable {i' j' n m : Num M}
open DiagramColumns (below_succ below_zero)

namespace Gap
variable (D : Gap hM X)
variable {A B C F Y Z : Obj hM X}
variable {O P Q : Pool hM X}

variable {D}

theorem Trace.adj (t : D.Trace P Y) (l : below n m) :
    below (addr (row Y n)) (addr (row Y m)) ∧
    ¬D.E (payload (row Y n)) (payload (row Y m)) :=
  (t m).1.1.2 n l

theorem Trace.low (t : D.Trace P Y) (l : below n m) :
    D.V (payload (row Y n)) (payload (row Y m)) := by
  apply (t n).2 (addr (row Y m))
  exact D.eligMono (fun _ _ g => ⟨g.1,fun j k => g.2 j (below_trans hM k l)⟩) (t m).1

theorem Trace.protected (t : D.Trace P Y) (l : below n m) (g : D.G (payload (row Y m)) Z) :
    ¬D.E (payload (row Y n)) Z :=
  fun e => (t.adj l).2 (D.absorb e g (t.low l))

theorem Trace.resid (t : D.Trace P Y)
    (k : ∀ i, get A i = addr (row Y i))
    (f : ∀ i, row B i = D.free (payload (row Y i)))
    (w : D.Spread A B R) (l : ¬below i' (get A n))
    (a : D.Meet P R i' Z) : D.Resid P n Y i' Z := by
  obtain ⟨j,rfl⟩ := w.loc _ (D.present a.2)
  have r := a.2
  unfold Offers at r
  rw [w.eqn,f,D.all] at r
  refine ⟨a.1,fun i b => ?_⟩
  have s : below i j := by
    rcases below_trichotomy hM n j with e|e|e
    · exact below_trans hM b e
    · exact e ▸ b
    · exact (l (by rw [k,k];exact (t.adj e).1)).elim
  rw [k]
  exact ⟨(t.adj s).1,t.protected s r⟩

theorem Trace.bound (t : D.Trace P Y)
    (k : ∀ i, get A i = addr (row Y i))
    (f : ∀ i, row B i = D.free (payload (row Y i)))
    (w : D.Spread A B R) (i) (z) (a : D.Elig (D.Meet P R) (get A i) z) :
    D.V (D.val (row B i)) z := by
  rw [f,D.eval]
  apply (t i).2 (get A i)
  exact ⟨t.resid k f w (below_irrefl hM _) a.1,
    D.bigMono (fun _ _ r =>
      ⟨t.resid k f w (fun s => below_irrefl hM _ (below_trans hM s r.2.1)) r.1,r.2⟩) a.2⟩

theorem Trace.solve (t : D.Trace P Y) (step : D.StepBad) : D.Solved P := by
  obtain ⟨A,k⟩ := tabulateNum (hM := hM) (X := X) (f := fun i => addr (row Y i))
    (by unfold addr;code_solve)
  obtain ⟨B,f⟩ := tabulate (f := fun i => D.free (payload (row Y i)))
    (by apply D.freeDef;unfold payload;code_solve)
  have a : Inc A := by intro i j l;rw [k,k];exact (t.adj l).1
  refine D.sparseSolved (P := P) a B ?_ ?_ ?_ (fun _ w => t.bound k f w) ?_ ?_
  · intro i
    rw [k,f,D.eval]
    exact D.eligMono (fun _ _ r => r.1) (t i).1
  · intro i j l
    rw [f,f,D.eval,D.eval]
    exact (t.adj l).2
  · intro i j z l _ g
    rw [f,D.eval]
    unfold Offers at g
    rw [f,D.all] at g
    exact t.protected l g
  · obtain ⟨F,u⟩ := tabulate (f := fun i => payload (row Y i))
      (by unfold payload;code_solve)
    have bad : D.Bad F := by intro i j l;rw [u,u];exact (t.adj l).2
    apply D.bigMono _ (step F bad)
    intro i z g
    unfold Offers
    rw [f,D.all,←u]
    exact g
  · exact ⟨_,f _⟩

theorem Origins.solve (o : D.Origins O) (d : Invariant P)
    (sub : ∀ i x, P i x → O i x) (step : D.StepBad) (select : D.Select)
    (b : D.Big P) : D.Solved P := by
  apply Classical.byContradiction
  intro h
  obtain ⟨Y,t⟩ := o.walk d sub select b h
  exact h (t.solve step)

end Gap
end Inner
#print axioms Inner.Gap.Origins.solve

end IHMS2.Internal.Chart
