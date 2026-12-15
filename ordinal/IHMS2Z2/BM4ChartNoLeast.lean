import IHMS2Z2.BM4ChartMinimalMass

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

/-- The permissions need only supply a bad sequence. Its addresses can repeat. -/
def Select := ∀ F, D.Desc F → ∃ (A B : Obj hM X), Inc A ∧
  (∀ i, D.val (row B i) = row F (get A i)) ∧
  D.Safe B ∧ D.Open (row B (zero M)) ∧ D.Live B

variable {D}

theorem Origins.noLeast (o : D.Origins O) (d : Invariant P)
    (sub : ∀ i x, P i x → O i x) (select : D.Select)
    (b : D.Big P) (no : ¬∃ i x, D.Least P i x) : D.Solved P := by
  obtain ⟨F,s,e⟩ := o.descending d sub b no
  obtain ⟨A,B,a,t,u⟩ := o.thinElig d sub s (fun i => (e i).1)
  obtain ⟨Y,y⟩ := subseq F A
  obtain ⟨C,R,c,w,safe,first,live⟩ := select Y (s.subseq a y)
  obtain ⟨K,k⟩ := subnums B C
  have inc : Inc K := incSub (A := B) t c k
  apply D.sparseSolved (P := P) inc R _ _ safe _ live first
  · intro i
    rw [k,w,y]
    exact u _
  · intro i j l
    rw [w,w,y,y]
    exact s.bad _ _ (a _ _ (c _ _ l))
  intro S p i z h
  have l := D.fall (D.sub h.1.2)
  rw [p.eqn,w,y] at l
  rw [w,y]
  apply Classical.byContradiction
  intro f
  exact (e _).2 _ _ (D.eligMono (Q := P) (fun _ _ g => g.1) h) f l

end Gap
end Inner

#print axioms Inner.Gap.Origins.noLeast

end IHMS2.Internal.Chart
