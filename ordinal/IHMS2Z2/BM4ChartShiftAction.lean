import IHMS2Z2.BM4ChartGateAgreement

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

namespace Letter
open scoped Classical
variable {P Q R s t : Obj hM X}

noncomputable def diff (a n : Num M) : Num M :=
  if h : below a n then succ (Classical.choose h) else zero M

theorem plusDiff (h : below n m) : plus n (diff n m) = m := by
  rw [diff,dif_pos h]
  exact Classical.choose_spec h

theorem diffEq (hM : Theory.Models M Z2) (a b n : Num M) : diff a b = n ↔
    (below a b ∧ plus a n = b) ∨ (¬below a b ∧ n = zero M) := by
  by_cases h : below a b
  · refine ⟨fun e => .inl ⟨h,e ▸ plusDiff h⟩,?_⟩
    rintro (⟨_,p⟩|⟨p,_⟩)
    · exact DiagramPairing.add_left_injective hM ((plusDiff h).trans p.symm)
    exact (p h).elim
  simp [diff,h,eq_comm]

theorem diffDef (a : NumExpr X f) (b : NumExpr X g) :
    NumExpr X (fun v => diff (f v) (g v)) := by
  apply NumExpr.ofGraph
  apply Scheme.congr (p := fun v =>
    (below (f (fst v)) (g (fst v)) ∧ plus (f (fst v)) (number (snd v)) = g (fst v)) ∨
    (¬below (f (fst v)) (g (fst v)) ∧ number (snd v) = zero M))
  · code_solve
  exact fun _ => (diffEq hM ..).symm

def OrdinaryOrMark (k : Num M) (x : Obj hM X) :=
  (∃ i j, below i k ∧ x = ticket hM X i j) ∨ ∃ n, x = num hM X n

theorem plainDef : Invariant (@OrdinaryOrMark M hM X) := by
  intro _ _ _ _
  unfold OrdinaryOrMark ticket mark num field
  repeat' pair_rule

theorem fit {P : Obj hM X} (u : OrdinaryOrMark (Tape.count P) A) : Fits P A := by
  rcases u with ⟨i,j,l,rfl⟩|⟨n,rfl⟩
  · simpa [Fits,ticket,mark,index] using l
  have z := below_ne hM (below_trans hM (self_succ hM (zero M)) (self_succ hM _))
  simp [Fits,num,index,Ne.symm z]

noncomputable def shift (k a : Num M) (x : Obj hM X) :=
  if kind x = zero M then x
  else if below a (payload x) then num hM X (diff a (payload x))
    else ticket hM X k (payload x)

theorem shiftDef (d : NumExpr X f) (e : NumExpr X g) (t : SetExpr X U) :
    SetExpr X (fun v => shift (f v) (g v) (U v)) := by
  unfold shift kind payload num ticket mark field
  repeat' first | apply diffDef | apply SetExpr.branch | pair_rule

theorem shifted (a : Num M) (u : OrdinaryOrMark m A) :
    Change hM X a m A (shift m a A) := by
  rcases u with ⟨i,j,l,rfl⟩|⟨n,rfl⟩
  · rw [shift,if_pos (by simp [ticket,mark])]
    exact .old _ _ l
  have z := below_ne hM (below_trans hM (self_succ hM (zero M)) (self_succ hM _))
  rw [shift,if_neg (by simpa only [num,kind_field] using Ne.symm z)]
  have p : payload (num hM X n) = n := by rw [num,payload_field]
  rw [p]
  by_cases h : below a n
  · rw [if_pos h]
    have r := plusDiff h
    have e := Change.keep (hM := hM) (X := X) (a := a) (k := m) (diff a n) (by rw [r];exact h)
    rw [r] at e
    exact e
  rw [if_neg h]
  apply Change.freeze
  rw [below_succ hM]
  rcases below_trichotomy hM n a with l|l|l
  · exact .inl l
  · exact .inr l
  exact (h l).elim

end Letter
end Inner
#print axioms Inner.Letter.shiftDef
#print axioms Inner.Letter.shifted

end IHMS2.Internal.Chart
