import IHMS2Z2.BM4ChartDiagonalColors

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

theorem split {p : Num M → Prop} (d : Closed hM X p) :
    ∃ A : Obj hM X, Inc A ∧ ((∀ i, p (get A i)) ∨ ∀ i, ¬p (get A i)) := by
  by_cases b : Wide p
  · obtain ⟨A,a,w⟩ := thin d b
    exact ⟨A,a,.inl w⟩
  obtain ⟨k,t⟩ := eventually b
  have c : Closed hM X (fun i => ¬p i) := by
    unfold Closed
    apply Scheme.not
    exact d
  obtain ⟨A,a,w⟩ := thin c (by
    intro n
    obtain ⟨i,l,u⟩ := Limits.above hM n k
    exact ⟨i,l,t i u⟩)
  exact ⟨A,a,.inr w⟩

theorem pairs (d : Test hM X q) : ∃ A : Obj hM X, Inc A ∧
    ((∀ i j, below i j → q (get A i) (get A j)) ∨
     (∀ i j, below i j → ¬q (get A i) (get A j))) := by
  let p := fun i k j => k = zero M ↔ q i j
  have c : Color hM X p := by
    intro _ _ _ _ _ _
    unfold p
    repeat' first | apply d | code_rule
  have e : Finite p := by
    intro i
    refine ⟨succ (succ (zero M)),fun j _ => ?_⟩
    by_cases h : q i j
    · exact ⟨zero M,zero_below hM _,fun _ => h,fun _ => rfl⟩
    exact ⟨succ (zero M),self_succ hM _,fun r => (below_ne hM (self_succ hM _) r.symm).elim,
      fun r => (h r).elim⟩
  obtain ⟨A,B,a,f⟩ := diagonal c e
  have t : Closed hM X (fun i => get B i = zero M) := by unfold Closed;code_solve
  obtain ⟨C,b,g⟩ := split t
  obtain ⟨Y,y⟩ := subnums A C
  refine ⟨Y,incSub a b y,?_⟩
  rcases g with u|u
  · left
    intro i j l
    rw [y,y]
    exact (f _ _ (b _ _ l)).mp (u i)
  · right
    intro i j l
    rw [y,y]
    exact fun r => u i ((f _ _ (b _ _ l)).mpr r)

def Robust (hM : Theory.Models M Z2) (X : Real M) (q : Num M → Num M → Prop) :=
  ∀ A : Obj hM X, Inc A → ¬∀ i j, below i j → ¬q (get A i) (get A j)

theorem rising (d : Test hM X q) (a : Robust hM X q) :
    ∃ B : Obj hM X, Inc B ∧ ∀ i j, below i j → q (get B i) (get B j) := by
  obtain ⟨B,b,t⟩ := pairs d
  exact ⟨B,b,t.resolve_right (a B b)⟩

theorem product {p : Num M → Num M → Prop} (d : Test hM X q)
    (a : Robust hM X q) (b : Robust hM X p) :
    ∃ i j, below i j ∧ q i j ∧ p i j := by
  obtain ⟨B,t,m⟩ := rising d a
  apply Classical.byContradiction
  intro h
  exact b B t (fun i j l v => h ⟨_,_,t _ _ l,m _ _ l,v⟩)

end Seq
end Inner
#print axioms Inner.Seq.pairs
#print axioms Inner.Seq.product

end IHMS2.Internal.Chart
