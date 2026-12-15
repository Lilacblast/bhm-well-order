import IHMS2Z2.BM4ChartTop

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

namespace Word
variable {A B C F Y Z : Obj hM X}
variable {E : Obj hM X → Obj hM X → Prop}

noncomputable def len (A : Obj hM X) := read (left A)
noncomputable def item (A : Obj hM X) (i : Num M) := row (right A) i

def In (A x : Obj hM X) := ∃ i, below i (len A) ∧ item A i = x

def Indexed (A p : Obj hM X) :=
  ∃ i, below i (len A) ∧ couple (token hM X i) (item A i) = p

def Pair (E : Obj hM X → Obj hM X → Prop) (p q) :=
  below (read (left p)) (succ (read (left q))) ∧ E (right p) (right q)

def Sorted (E : Obj hM X → Obj hM X → Prop) (A : Obj hM X) :=
  ∀ i j, below i j → below j (len A) → E (item A j) (item A i)

def Weak (E : Obj hM X → Obj hM X → Prop) (A B : Obj hM X) :=
  ∀ i, below i (len A) → below i (len B) ∧ E (item A i) (item B i)

theorem lenDef : Weight (@len M hM X) := by
  intro _ _
  unfold len;repeat' pair_rule

theorem itemDef (a : SetExpr X U) (b : NumExpr X f) :
    SetExpr X (fun v => item (U v) (f v)) := by
  unfold item;repeat' pair_rule

theorem inDef : Binary (@In M hM X) := by
  intro _ _ _ _
  unfold In
  repeat' first | apply itemDef | apply lenDef | pair_rule

theorem indexedDef : Binary (@Indexed M hM X) := by
  intro _ _ _ _
  unfold Indexed
  repeat' first | apply itemDef | apply lenDef | pair_rule

theorem bounded (A : Obj hM X) : Seq.Bounded (Indexed A) := by
  obtain ⟨F,v⟩ := tabulate (f := fun i => couple (token hM X i) (item A i))
    (by repeat' first | apply itemDef | pair_rule)
  refine ⟨F,len A,?_⟩
  rintro _ ⟨j,l,rfl⟩
  exact ⟨j,l,v j⟩

theorem pairDef (d : Binary E) : Binary (Pair E) := by
  intro _ _ _ _
  unfold Pair
  repeat' first | apply d | pair_rule

theorem weakOfDom (tr : ∀ {x y z}, E x y → E y z → E x z) (s : Sorted E B)
    (p : Seq.Dom (Pair E) (Indexed A) (Indexed B)) : Weak E A B := by
  intro i l
  obtain ⟨_,⟨j,k,rfl⟩,v,t⟩ := p _ ⟨i,l,rfl⟩
  simp only [left_couple,right_couple,read_token] at v t
  rcases (below_succ hM _ _).mp v with a|rfl
  · exact ⟨below_trans hM a k,tr t (s _ _ a k)⟩
  exact ⟨k,t⟩

theorem numGood {p : Num M → Num M} (d : NumExpr X (fun v : OrdType hM => p (number v))) :
    ¬∀ i j, below i j → ¬below (p i) (succ (p j)) := by
  obtain ⟨T,u⟩ := tabulateNum (f := p) d
  have q : Closed hM X (fun n => ∃ i, get T i = n) := by
    unfold Closed
    code_solve
  obtain ⟨n,⟨i,h⟩,m⟩ := q.ambient.min hM ⟨_,zero M,rfl⟩
  rw [u] at h
  intro b
  apply b _ _ (self_succ hM i)
  apply (below_succ hM _ _).mpr
  rcases below_trichotomy hM (p i) (p (succ i)) with t|t|t
  · exact .inl t
  · exact .inr t
  · rw [h] at t
    exact (m _ t ⟨_,u _⟩).elim

end Word
end Inner
#print axioms Inner.Word.weakOfDom
#print axioms Inner.Word.numGood

end IHMS2.Internal.Chart
