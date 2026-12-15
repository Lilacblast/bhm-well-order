import IHMS2Z2.BM4ChartCoordinates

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

namespace Word
variable (D : Scale hM X)

def Pad (i : Num M) (x y : Obj hM X) :=
  below i (len x) → below i (len y) ∧ D.le (item x i) (item y i)

theorem padDef : Transition (Pad D) := by
  intro _ _ _ _ _ _
  unfold Pad
  repeat' first | apply D.defn | apply lenDef | apply itemDef | code_rule

def padded (i : Num M) : Scale hM X where
  le := Pad D i
  defn := by intro _ _ _ _;apply padDef <;> code_solve
  total x y := by
    by_cases f : below i (len x)
    · by_cases g : below i (len y)
      · exact (D.total (item x i) (item y i)).imp
          (fun a _ => ⟨g,a⟩) (fun a _ => ⟨f,a⟩)
      · exact .inr (fun l => (g l).elim)
    exact .inl (fun l => (f l).elim)
  tr := fun a b l => ⟨(b (a l).1).1,D.tr (a l).2 (b (a l).1).2⟩

def columns : Coordinates hM X := ⟨padded D,padDef D⟩

def lex : Scale hM X := (columns D).order

theorem paddedWhole (w : Whole D.le) (i : Num M) : Whole (Pad D i) := by
  have e : Action (fun x : Obj hM X => left x) := by intro _ _;repeat' pair_rule
  have k : Action (fun x : Obj hM X => item x i) := by intro _ _;apply itemDef <;> code_solve
  have a := (Scale.natural hM X).pullWhole (Scale.naturalWhole hM X) e
  refine Well.change (Whole.combine a ((Scale.natural hM X).pull _ e).defn (w.map (f := fun x => item x i) k)) ?_
  intro x y _ _ t l
  refine ⟨?_,t.2⟩
  rcases (below_succ hM (len x) (len y)).mp t.1 with r|r
  · exact below_trans hM l r
  rw [← r];exact l

theorem ofWeak (e : Weak D.le A B) : (lex D).le A B :=
  fun i _ l => e i l

theorem toEq (e : (lex D).Tie A B) (i : Num M) (l : below i (len A)) :
    below i (len B) ∧ D.Tie (item A i) (item B i) := by
  have k : Pad D i A B ∧ Pad D i B A := ((columns D).tie A B).mp e i
  exact ⟨(k.1 l).1,(k.1 l).2,(k.2 (k.1 l).1).2⟩

theorem bound (w : Whole D.le) (n : Num M) :
    Well (lex D).le (fun x => below (len x) (succ n)) := by
  have a := (columns D).prefixes (paddedWhole D w) n
  intro F t b
  apply a F (fun _ => trivial)
  intro i j l p
  apply b i j l
  apply ofWeak
  intro k f
  apply p k _ f
  rcases (below_succ hM _ _).mp (t i) with h|h
  · exact below_trans hM f h
  rw [← h];exact f

end Word
end Inner

#print axioms Inner.Word.bound
#print axioms Inner.Word.toEq

end IHMS2.Internal.Chart
