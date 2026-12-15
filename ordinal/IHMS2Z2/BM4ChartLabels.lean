import IHMS2Z2.BM4ChartWell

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

variable {A B C : Obj hM X → Prop}
variable {E H : Obj hM X → Obj hM X → Prop}
variable {F Y Z : Obj hM X}


structure Coloring (hM : Theory.Models M Z2) (X : Real M) where
  tag : Obj hM X → Obj hM X
  tagDef : Action tag
  lt : Obj hM X → Obj hM X → Prop
  ltDef : Binary lt
  wf : NoFall lt

namespace Coloring

variable (K : Coloring hM X)

def Slice (A : Obj hM X → Prop) (k x) := A x ∧ K.tag x = k
def Lower (A : Obj hM X → Prop) (k x) := A x ∧ K.lt (K.tag x) k
def Drops (E : Obj hM X → Obj hM X → Prop) (A : Obj hM X → Prop) :=
  ∀ x y, A x → A y → ¬E x y → K.tag x = K.tag y ∨ K.lt (K.tag y) (K.tag x)

theorem sliceDef (d : Query A) : Binary (K.Slice A) := by
  intro _ _ _ _
  unfold Slice
  repeat' first | apply d | apply K.tagDef | code_rule

theorem lowerDef (d : Query A) : Binary (K.Lower A) := by
  intro _ _ _ _
  unfold Lower
  repeat' first | apply d | apply K.ltDef | apply K.tagDef | code_rule

theorem merge (h : K.Drops E A) (parts : ∀ k, Well E (K.Slice A k)) :
    Well E A := by
  intro F m b
  have p : Query (fun k => ∀ n, ¬ K.tag (row F n) = k) := by
    intro _ _
    repeat' first | apply K.tagDef | code_rule
  have avoid := K.wf.ind (P := fun k => ∀ n, ¬ K.tag (row F n) = k) K.ltDef p (by
    intro k ih n w
    obtain ⟨T,t,u⟩ := tailStream hM X n
    obtain ⟨G,g⟩ := subseq F T
    apply parts k G _ (b.sub t g)
    intro i
    rw [g]
    refine ⟨m _,?_⟩
    rcases h _ _ (m n) (m _) (b n _ (u i)) with a|a
    · exact a.symm.trans w
    · rw [w] at a
      exact (ih _ a _ rfl).elim)
  exact avoid _ (zero M) rfl

theorem lowerGood (h : K.Drops E A) {k : Obj hM X}
    (parts : ∀ j, K.lt j k → Well E (K.Slice A j)) :
    Well E (K.Lower A k) := by
  apply K.merge (fun x y a b => h x y a.1 b.1)
  intro j F m
  have t := (m (zero M)).1.2
  rw [(m (zero M)).2] at t
  exact parts j t F (fun i => ⟨(m i).1.1,(m i).2⟩)

theorem byLabel (e : Binary E) (d : Query A) (h : K.Drops E A)
    (f : ∀ k, Well E (K.Lower A k) → Well E (K.Slice A k)) : Well E A := by
  apply K.merge h
  exact K.wf.ind K.ltDef (wellByFamily e (K.sliceDef d))
    (fun k ih => f k (K.lowerGood h ih))

end Coloring
end Inner
#print axioms Inner.Coloring.byLabel

end IHMS2.Internal.Chart
