import IHMS2Z2.BM4ChartOrderOfMoves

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

noncomputable def ticket (hM : Theory.Models M Z2) (X : Real M) (k n : Num M) :=
  mark (token hM X k) n

theorem numRender (P : Obj hM X) (n : Num M) : render P (num hM X n) = num hM X n := by
  have t := below_ne hM (below_trans hM (self_succ hM (zero M)) (self_succ hM _))
  simp only [render,renderName,num,kind_field,payload_field,if_neg (Ne.symm t)]

theorem stopRender (P : Obj hM X) : render P (stop hM X) = stop hM X := by
  have t := below_ne hM (self_succ hM (zero M))
  simp only [render,renderName,stop,kind_field,payload_field,if_neg (Ne.symm t)]

theorem ticketRender (P : Obj hM X) (i n : Num M) :
    render P (ticket hM X i n) = mark (Tape.slot P i) n := by
  simp [render,ticket,mark,renderName,index]

inductive Change (hM : Theory.Models M Z2) (X : Real M) (a k : Num M) :
    Obj hM X → Obj hM X → Prop
  | old (i n : Num M) (l : below i k) :
      Change hM X a k (ticket hM X i n) (ticket hM X i n)
  | freeze (n : Num M) (l : below n (succ a)) :
      Change hM X a k (num hM X n) (ticket hM X k n)
  | keep (n : Num M) (l : below a (plus a n)) :
      Change hM X a k (num hM X (plus a n)) (num hM X n)

theorem Change.read {b : Obj hM X} (g : Tape.Good P)
    (f : Before (Tape.bound P) (left s)) (p : Change hM X n (Tape.count P) A B) :
    Raised s n (render P A) (render (Tape.push P s b) B) := by
  cases p with
  | old i j l =>
    rw [ticketRender,ticketRender,(Tape.prefix_push P s b).2 _ l]
    exact .old _ _ (Tape.stampStrict ((g.2.1 _ l).trans f))
  | freeze j l =>
    rw [numRender,ticketRender,Tape.pushed]
    exact .freeze _ l
  | keep j l =>
    rw [numRender,numRender]
    exact .keep _ l

end Letter
end Inner
#print axioms Inner.Letter.Change.read

end IHMS2.Internal.Chart
