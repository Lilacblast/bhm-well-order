import IHMS2Z2.BM4ChartStampTape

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

noncomputable def push (P s b : Obj hM X) :=
  couple (token hM X (succ (count P)))
    (couple b (array (fun i => if i = count P then s else slot P i)))

theorem pushDef (d : SetExpr X U) (e : SetExpr X V) (l : SetExpr X W) :
    SetExpr X (fun v => push (U v) (V v) (W v)) := by
  unfold push count slot
  apply SetExpr.couple
  · repeat' first | apply Word.lenDef | pair_rule
  apply SetExpr.couple l
  apply SetExpr.arrayOf (f := fun v i =>
    if i = Word.len (U v) then V v else row (right (right (U v))) i)
  apply SetExpr.branch <;> repeat' first | apply Word.lenDef | pair_rule

@[simp] theorem count_push (P s b : Obj hM X) : count (push P s b) = succ (count P) := by
  simp [count,push,Word.len]
@[simp] theorem bound_push (P s b : Obj hM X) : bound (push P s b) = b := by
  simp [bound,push]
theorem slot_push (P s b : Obj hM X) (i : Num M) :
    slot (push P s b) i = if i = count P then s else slot P i := by
  unfold slot push
  rw [right_couple,right_couple]
  apply arrayRow
  apply SetExpr.branch <;> repeat' first | apply Word.lenDef | pair_rule

@[simp] theorem pushed (P s b : Obj hM X) : slot (push P s b) (count P) = s := by
  rw [slot_push,if_pos rfl]

theorem prefix_push (P s b : Obj hM X) : Prefix P (push P s b) := by
  constructor
  · rw [count_push]
    exact below_trans hM (self_succ hM _) (self_succ hM _)
  intro i w
  rw [slot_push,if_neg (below_ne hM w)]

theorem Good.push (d : Good P) (u : Before (bound P) (left s))
    (t : Before (left s) b) (r : Rank b) : Good (Tape.push P s b) := by
  have q := prefix_push P s b
  have k (i) (h : below i (count P)) : key (Tape.push P s b) i = key P i := by
    rw [key,q.2 _ h];rfl
  have l : key (Tape.push P s b) (count P) = left s := by rw [key,pushed]
  unfold Good
  rw [count_push,bound_push]
  refine ⟨r,?_,?_⟩
  · intro i h
    rcases (below_succ hM _ _).mp h with p|rfl
    · rw [k i p];exact ((d.2.1 i p).trans u).trans t
    rw [l];exact t
  intro i j w h
  rcases (below_succ hM _ _).mp h with p|p
  · rw [k i (below_trans hM w p),k j p];exact d.2.2 i j w p
  subst j
  rw [k i w,l];exact (d.2.1 i w).trans u

/-- The cutoff ticket always exists in the target tape. Retired stamps
    remain allocated, including after undoing a move at an old exit. -/
def Extends (P Q : Obj hM X) (n : Num M) :=
  Prefix P Q ∧ below (count P) (succ n) ∧ below n (count Q)

theorem extendsDef : Transition (fun n P Q => Extends (hM := hM) (X := X) P Q n) := by
  intro _ _ _ _ _ _
  unfold Extends count
  repeat' first | apply prefixDef | apply Word.lenDef | pair_rule

theorem added (P s b : Obj hM X) : Extends P (push P s b) (count P) :=
  ⟨prefix_push ..,self_succ hM _,by rw [count_push];exact self_succ hM _⟩

theorem Extends.later (v : Extends P Q n) (w : Prefix Q R) : Extends P R n :=
  ⟨v.1.trans w,v.2.1,w.within v.2.2⟩

theorem Extends.earlier (v : Extends Q R n) (w : Prefix P Q) : Extends P R n := by
  refine ⟨w.trans v.1,?_,v.2.2⟩
  rcases (below_succ hM _ _).mp w.1 with l|e
  · exact below_trans hM l v.2.1
  rw [e];exact v.2.1

theorem Extends.cut (v : Extends P Q n) (g : Good Q) : Cut Q n (key Q n) :=
  fun _ w => g.rising w v.2.2

theorem Extends.keep (v : Extends P Q n) (w : Prefix Q R) :
    key R n = key Q n := congrArg left (w.2 n v.2.2)

end Tape
end Inner
#print axioms Inner.Tape.Good.push
#print axioms Inner.Tape.Extends.earlier
#print axioms Inner.Tape.Extends.later

end IHMS2.Internal.Chart
