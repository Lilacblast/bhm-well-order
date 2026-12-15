import IHMS2Z2.BM4ChartSelectiveGap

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

namespace Seq
variable {A B C F Y Z : Obj hM X}
variable {r : Num M → Num M → Num M → Prop} {q : Num M → Num M → Prop}
variable {a b c : Num M}
variable {l : OrdType hM → Num M}

def Wide (p : Num M → Prop) := ∀ n, ∃ j, below n j ∧ p j
def Large (R : Obj hM X) := Wide R.has

def Test (hM : Theory.Models M Z2) (X : Real M) (p : Num M → Num M → Prop) :=
  ∀ {f g : OrdType hM → Num M}, NumExpr X f → NumExpr X g →
    Form X (fun v => p (f v) (g v))

def Color (hM : Theory.Models M Z2) (X : Real M) (p : Num M → Num M → Num M → Prop) :=
  ∀ {f g l : OrdType hM → Num M}, NumExpr X f → NumExpr X g → NumExpr X l →
    Form X (fun v => p (f v) (g v) (l v))

def Finite (r : Num M → Num M → Num M → Prop) :=
  ∀ i, ∃ b, ∀ j, below i j → ∃ a, below a b ∧ r i a j

theorem largeDef : Query (@Large M hM X) := by
  intro _ _
  unfold Large Wide
  repeat' pair_rule

theorem eventually {p : Num M → Prop} (e : ¬Wide p) :
    ∃ b, ∀ j, below b j → ¬p j := by
  apply Classical.byContradiction
  intro h
  apply e
  intro b
  apply Classical.byContradiction
  intro g
  exact h ⟨b,fun j l p => g ⟨j,l,p⟩⟩

theorem pigeonhole (d : Test hM X q) (b : Num M)
    (e : Wide (fun i => ∃ a, below a b ∧ q a i)) : ∃ a, below a b ∧ Wide (q a) := by
  have s : Closed hM X (fun b => Wide (fun i => ∃ a, below a b ∧ q a i) →
      ∃ a, below a b ∧ Wide (q a)) := by
    unfold Closed Wide
    repeat' first | apply d | code_rule
  refine s.ambient.ind hM ?_ ?_ b e
  · intro h
    obtain ⟨_,_,a,l,_⟩ := h (zero M)
    exact (below_zero hM a l).elim
  intro n ih g
  by_cases w : Wide (q n)
  · exact ⟨n,self_succ hM _,w⟩
  obtain ⟨t,v⟩ := eventually w
  have u : Wide (fun i => ∃ a, below a n ∧ q a i) := by
    intro i
    obtain ⟨k,l,p⟩ := Limits.above hM i t
    obtain ⟨j,z,a,m,c⟩ := g k
    refine ⟨j,below_trans hM l z,a,?_,c⟩
    exact ((below_succ hM _ _).mp m).resolve_right (fun eq => v _ (below_trans hM p z) (eq ▸ c))
  obtain ⟨a,l,f⟩ := ih u
  exact ⟨a,(below_succ hM _ _).mpr (.inl l),f⟩

theorem persistent (d : Color hM X r) (cover : Finite r)
    (u : Large R) (i : Num M) :
    ∃ (k : Num M) (S : Obj hM X), Large S ∧ ∀ j, S.has j → R.has j ∧ below i j ∧ r i k j := by
  let p := fun k j => R.has j ∧ below i j ∧ r i k j
  have t : Test hM X p := by
    intro _ _ _ _
    unfold p
    repeat' first | apply d | code_rule
  obtain ⟨b,w⟩ := cover i
  obtain ⟨k,_,e⟩ := pigeonhole t b (by
    intro n
    obtain ⟨m,l,g⟩ := Limits.above hM n i
    obtain ⟨j,a,y⟩ := u m
    have z := below_trans hM g a
    obtain ⟨c,s,v⟩ := w j z
    exact ⟨j,below_trans hM l a,c,s,y,z,v⟩)
  have h : Closed hM X (p k) := by
    unfold Closed
    apply t <;> code_solve
  obtain ⟨S,f⟩ := h.make
  refine ⟨k,S,?_,fun j => (f j).mp⟩
  intro n
  obtain ⟨j,l,v⟩ := e n
  exact ⟨j,l,(f j).mpr v⟩

end Seq
end Inner
#print axioms Inner.Seq.pigeonhole
#print axioms Inner.Seq.persistent

end IHMS2.Internal.Chart
