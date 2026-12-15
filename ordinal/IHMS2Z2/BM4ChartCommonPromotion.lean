import IHMS2Z2.BM4ChartLocalPromotion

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

open Word

inductive Role where
  | idle
  | base
  | active

def Act (base k : Num M) (x y : Obj hM X) : Role → Prop
  | .idle => x = y
  | .base => x = num hM X base ∧ y = num hM X (zero M)
  | .active => Change hM X base k x y

def KeyPrefix (A B : Obj hM X) (i : Num M) :=
  ∀ j, below j i → kind (item A j) = kind (item B j) ∧
    payload (item A j) = payload (item B j)

structure Move (P A C : Obj hM X) (a : Num M) (r : Num M → Role) : Prop where
  good : Tape.Good P
  fit : Tape.Typed P A
  size : len C = len A
  act : ∀ i, below i (len A) → Act a (Tape.count P) (item A i) (item C i) (r i)

variable {r u : Num M → Role} {b c : Obj hM X}

theorem previous (P Q : Obj hM X) (l : below n (len A)) (w : below n (len B))
    (d : (columns (order hM X)).EqualUntil (Tape.printWord P A) (Tape.printWord Q B) n) :
    KeyPrefix A B n := by
  intro i h
  have p : Pad (order hM X) i (Tape.printWord P A) (Tape.printWord Q B) ∧
      Pad (order hM X) i (Tape.printWord Q B) (Tape.printWord P A) := d i h
  simp only [Pad,Tape.size,Tape.look] at p
  have e := (tie ..).mp ⟨(p.1 (below_trans hM h l)).2,(p.2 (below_trans hM h w)).2⟩
  simp only [render,kind_field,payload_field,name_field] at e
  exact ⟨e.1,e.2.2⟩

theorem Move.reflect (v : Move P A C n r) (w : Move Q B D n u)
    (p : Before (Tape.bound P) (left s)) (q : Before (Tape.bound Q) (left s))
    (sync : ∀ i, below i (len A) → below i (len B) → KeyPrefix A B i → r i = u i) :
    (lex (order hM X)).le (Tape.printWord P A) (Tape.printWord Q B) ↔
      (lex (order hM X)).le (Tape.printWord (Tape.push P s b) C)
        (Tape.printWord (Tape.push Q s c) D) := by
  apply alignedWords (s := s) (n := n) (by simp [v.size]) (by simp [w.size])
  intro i e h k
  rw [Tape.size] at h k
  simp only [Tape.look]
  have x := v.act i h
  have y := w.act i k
  have z := sync i h k (previous P Q h k e)
  rw [←z] at y
  cases j : r i with
  | idle =>
    rw [j,Act] at x y
    rw [←x,←y,keep (Tape.prefix_push P s b) (v.fit i h),keep (Tape.prefix_push Q s c) (w.fit i k)]
    exact .inl ⟨rfl,rfl⟩
  | base =>
    rw [j,Act] at x y
    rw [x.1,x.2,y.1,y.2,numRender,numRender,numRender,numRender]
    exact .inr (.inl ⟨rfl,rfl⟩)
  | active =>
    rw [j,Act] at x y
    exact .inr (.inr ⟨x.read v.good p,y.read w.good q⟩)

end Letter
end Inner
#print axioms Inner.Letter.Move.reflect

end IHMS2.Internal.Chart
