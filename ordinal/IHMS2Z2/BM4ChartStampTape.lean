import IHMS2Z2.BM4ChartArrays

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

variable {A B C D F G Y Z : Obj hM X}
variable {E H : Obj hM X → Obj hM X → Prop}

namespace Tape
open scoped Classical
variable {P Q R s t a b c : Obj hM X}

noncomputable def count (P : Obj hM X) := Word.len P
noncomputable def bound (P : Obj hM X) := left (right P)
noncomputable def slot (P : Obj hM X) (i : Num M) := row (right (right P)) i
noncomputable def key (P : Obj hM X) (i : Num M) := left (slot P i)

def Good (P : Obj hM X) :=
  Rank (bound P) ∧
  (∀ i, below i (count P) → Before (key P i) (bound P)) ∧
  ∀ i j, below i j → below j (count P) → Before (key P i) (key P j)

def Prefix (P Q : Obj hM X) :=
  below (count P) (succ (count Q)) ∧
    ∀ i, below i (count P) → slot Q i = slot P i

def Cut (P : Obj hM X) (n : Num M) (a : Obj hM X) :=
  ∀ i, below i (count P) → (Before (key P i) a ↔ below i n)

theorem goodDef : Query (@Good M hM X) := by
  intro _ _
  unfold Good bound key slot count
  repeat' first | apply SetExpr.rank | apply Word.lenDef | pair_rule

theorem prefixDef : Binary (@Prefix M hM X) := by
  intro _ _ _ _
  unfold Prefix count slot
  repeat' first | apply Word.lenDef | pair_rule

theorem cutDef : Transition (fun n P a => Cut (hM := hM) (X := X) P n a) := by
  intro _ _ _ _ _ _
  unfold Cut count key slot
  repeat' first | apply Word.lenDef | pair_rule

theorem Prefix.within (p : Prefix P Q) (h : below n (count P)) : below n (count Q) := by
  rcases (below_succ hM _ _).mp p.1 with l|e
  · exact below_trans hM h l
  rw [← e];exact h

theorem Prefix.self (P : Obj hM X) : Prefix P P :=
  ⟨self_succ hM _,fun _ _ => rfl⟩

theorem Prefix.trans (p : Prefix P Q) (q : Prefix Q R) : Prefix P R := by
  refine ⟨?_,fun i k => (q.2 _ (p.within k)).trans (p.2 _ k)⟩
  rcases (below_succ hM _ _).mp p.1 with l|e
  · exact below_trans hM l q.1
  rw [e]
  exact q.1

theorem Cut.restrict (k : Cut Q n a) (p : Prefix P Q) : Cut P n a := by
  intro i h
  unfold key
  rw [←p.2 _ h]
  exact k i (p.within h)

theorem Good.rising (d : Good P) (u : below n (count P)) (v : below m (count P)) :
    Before (key P n) (key P m) ↔ below n m := by
  refine ⟨?_,fun h => d.2.2 n m h v⟩
  intro h
  rcases below_trichotomy hM n m with t|rfl|t
  · exact t
  · exact False.elim (Before.irrefl _ h)
  exact False.elim (Before.irrefl _ (h.trans (d.2.2 _ _ t u)))

theorem Good.classify (d : Good P) (n : Num M) :
    ∃ a, Cut P n a := by
  by_cases h : below n (count P)
  · exact ⟨key P n,fun _ b => d.rising b h⟩
  refine ⟨bound P,fun i w => ⟨?_,fun _ => d.2.1 _ w⟩⟩
  intro _
  rcases below_trichotomy hM n (count P) with r|r|r
  · exact (h r).elim
  · rw [r];exact w
  exact below_trans hM w r

end Tape
end Inner
#print axioms Inner.Tape.Good.classify
#print axioms Inner.Tape.Cut.restrict

end IHMS2.Internal.Chart
