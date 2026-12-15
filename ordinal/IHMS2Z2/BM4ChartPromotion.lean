import IHMS2Z2.BM4ChartGoodLimit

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

def Next (R : Obj hM X) : Pool hM X :=
  fun i x => D.Offers R i x ∧ D.V (D.val (row R i)) x

theorem nextDef (R : Obj hM X) : Invariant (D.Next R) := by
  intro _ _ _ _
  unfold Next
  repeat' first | apply D.offersDef | apply D.vDef | apply D.valDef | code_rule

variable {D}

theorem Good.closed (r : D.Good O R) (o : D.Origins O) :
    ∀ i x, D.Offers R i x → O i x :=
  fun i _ g => o.closed (r.src i (D.present g)) (D.sub g)

theorem Good.next (r : D.Good O R) (o : D.Origins O) : D.Big (D.Next R) :=
  D.bigMono (fun i x a => ⟨a.1,r.bound i x a⟩) (o.promote (r.closed o) r.live)

theorem Good.promote (r : D.Good O R) (o : D.Origins O)
    (a : D.limits.Across R Y) (w : ∀ i, ¬below i n → row Y i = row S i)
    (l : ¬below m n) (t : D.Elig (D.Offers Y) m T) :
    D.Elig (D.Meet (D.Next R) S) m T := by
  have g := D.eligMono (D.pull a) t
  have e : D.Offers S m T := by unfold Offers; rw [←w m l];exact t.1
  have sub : ∀ i x, D.After (D.Offers Y) m T i x → O i x :=
    fun i x k => r.closed o i x (D.pull a i x k.1)
  refine ⟨⟨⟨g.1,r.bound m T g⟩,e⟩,?_⟩
  apply D.bigMono _ (o.promote sub t.2)
  intro i x b
  have q := D.eligMono (Q := D.Offers R) (fun j y s => D.pull a j y s.1) b
  have u : ¬below i n := fun z => l (below_trans hM b.1.2.1 z)
  refine ⟨⟨⟨q.1,r.bound i x q⟩,?_⟩,b.1.2⟩
  unfold Offers
  rw [←w i u]
  exact b.1.1

theorem Piece.across (p : D.Piece (D.Next R) S n)
    (v : ∀ i, below i n → row Y i = row R i)
    (w : ∀ i, ¬below i n → row Y i = row S i) : D.limits.Across R Y := by
  intro i
  change D.Keep (row R i) (row Y i)
  by_cases l : below i n
  · exact Or.inl (v i l).symm
  rw [w i l]
  by_cases b : row S i = D.vacant
  · exact .inr (.inl b)
  exact .inr (.inr ⟨b,(p.src i b).1⟩)

theorem Piece.pivot (p : D.Piece (D.Next R) S n)
    (v : ∀ i, below i n → row Y i = row R i)
    (w : ∀ i, ¬below i n → row Y i = row S i) : D.limits.Pivot R Y n := by
  refine ⟨fun i l => (v i l).symm,?_,?_⟩
  · rw [w n (below_irrefl hM _)]
    intro e
    have g := D.fall (D.sub (p.src n (D.openLive p.first.1)).1.1)
    rw [e] at g
    exact below_irrefl hM _ g
  · rw [w n (below_irrefl hM _)]
    exact p.first.1

end Gap
end Inner
#print axioms Inner.Gap.Good.promote
#print axioms Inner.Gap.Piece.pivot

end IHMS2.Internal.Chart
