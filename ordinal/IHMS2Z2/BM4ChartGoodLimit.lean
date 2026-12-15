import IHMS2Z2.BM4ChartTrace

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

theorem openLive (e : D.Open R) : R ≠ D.vacant := by
  obtain ⟨x,rfl⟩ := e
  exact D.live _

theorem openOffers (e : D.Open R) (a : D.G (D.val R) S) : D.allow R S := by
  obtain ⟨x,rfl⟩ := e
  rw [D.eval] at a
  exact (D.all ..).mpr a

theorem liveLimit (step : D.StepBad) (s : D.Separated R)
    (u : ∀ n, ∃ k, below n k ∧ D.Open (row R k)) : D.Live R := by
  have c : Closed hM X (fun i => D.Open (row R i)) := by
    unfold Closed
    apply D.openDef
    code_solve
  obtain ⟨A,a,t⟩ := thin c u
  obtain ⟨F,w⟩ := tabulate (f := fun i => D.val (row R (get A i)))
    (by apply D.valDef;code_solve)
  have b : D.Bad F := by
    intro i j l
    rw [w,w]
    exact s _ _ (a i j l) (D.openLive (t i)) (D.openLive (t j))
  obtain ⟨S,e,g⟩ := step _ b
  refine ⟨S,e,fun n => ?_⟩
  obtain ⟨i,r⟩ := g n
  rw [w] at r
  exact ⟨get A i,D.openOffers (t i) r⟩

theorem goodLimit (O : Pool hM X) (step : D.StepBad) : D.limits.Limit (D.Good O) := by
  intro Y h u
  have same (j) : ∃ R, D.Good O R ∧ D.limits.Across R Y ∧
      row R j = row Y j ∧ ∀ i, below i j → row R i = row Y i := by
    obtain ⟨R,r,a,w⟩ := h j
    exact ⟨R,r,a,w j (self_succ hM _),fun i l => w i ((below_succ hM _ _).mpr (.inl l))⟩
  have s : D.Separated Y := by
    intro i j l x y
    obtain ⟨R,r,_,w,e⟩ := same j
    rw [←w] at y ⊢
    rw [←e i l] at x ⊢
    exact r.bad _ _ l x y
  refine ⟨?_,s,?_,?_,D.liveLimit step s u⟩
  · intro i p
    obtain ⟨R,r,_,w,_⟩ := same i
    rw [←w] at p ⊢
    exact r.src i p
  · intro i j z l x g
    obtain ⟨R,r,a,_,e⟩ := same j
    rw [←e i l] at x ⊢
    exact r.safe i j z l x (D.pull a j z g)
  · intro i z b
    obtain ⟨R,r,a,w,_⟩ := same i
    rw [←w]
    exact r.bound i z (D.eligMono (D.pull a) b)

theorem initial (o : D.Origins O) (step : D.StepBad) (select : D.Select)
    (b : D.Big O) : ∃ R, D.Good O R := by
  obtain ⟨R,k,p⟩ := o.solve o.defn (fun _ _ a => a) step select b
  refine ⟨R,(fun i r => (p.src i r).1),p.bad,p.safe,?_,p.live⟩
  intro i z a
  exact p.bound i z (D.eligMono (fun j _ g =>
    ⟨o.closed (p.src j (D.present g)).1 (D.sub g),g⟩) a)

end Gap
end Inner
#print axioms Inner.Gap.goodLimit
#print axioms Inner.Gap.initial

end IHMS2.Internal.Chart
