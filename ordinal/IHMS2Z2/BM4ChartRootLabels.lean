import IHMS2Z2.BM4ChartRootClasses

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

namespace Coordinates
variable (P : Coordinates hM X)

def window (m : Num M) : Coordinates hM X where
  atPos i := {
    le := fun x y => below i m → (P.atPos i).le x y
    defn := by intro _ _ _ _;repeat' first | apply P.defn | code_rule
    total := fun x y => ((P.atPos i).total x y).imp (fun e _ => e) (fun e _ => e)
    tr := fun a b u => (P.atPos i).tr (a u) (b u) }
  defn := by
    intro f u v _ _ _
    change Form X (fun x => below (f x) m → (P.atPos (f x)).le (u x) (v x))
    repeat' first | apply P.defn | code_rule

theorem windowLE (e : P.order.le A B) (m : Num M) : (P.window m).order.le A B := by
  intro i p l
  exact e i (fun j u => p j u (below_trans hM u l))

theorem windowTie (A B : Obj hM X) (m : Num M) :
    (P.window m).order.Tie A B ↔ ∀ i, below i m → (P.atPos i).Tie A B := by
  rw [(P.window m).tie]
  exact ⟨fun h i l => ⟨(h i).1 l,(h i).2 l⟩,
    fun h i => ⟨fun l => (h i l).1,fun l => (h i l).2⟩⟩

theorem windowWhole (h : ∀ i, Whole (P.atPos i).le) (m : Num M) :
    Whole (P.window m).order.le :=
  Well.change (P.prefixes h m) (fun _ _ _ _ p i _ l => p i l)

end Coordinates

namespace Word
variable (D : Scale hM X) (w : Whole D.le) (m : Num M)
variable {f : Obj hM X → Obj hM X} (d : Action f)

noncomputable def rootColors (w : Whole D.le) (m : Num M) {f : Obj hM X → Obj hM X}
    (d : Action f) : Coloring hM X :=
  ((columns D).window m).order.coloring ((columns D).windowWhole (paddedWhole D w) m) f d

theorem rootEq (w : Whole D.le) (m : Num M) (d : Action f) (A B : Obj hM X) :
    (rootColors D w m d).tag A = (rootColors D w m d).tag B ↔
      ∀ i, below i m → (padded D i).Tie (f A) (f B) :=
  (((columns D).window m).order.repEq _ _).trans ((columns D).windowTie _ _ _)

theorem rootDrops (w : Whole D.le) (m : Num M) (d : Action f) (P : Obj hM X → Prop) :
    (rootColors D w m d).Drops (fun x y => (lex D).le (f x) (f y)) P := by
  apply Scale.drops (f := f)
  intro x y _ _ t
  exact (columns D).windowLE (((lex D).total _ _).resolve_left t) _

end Word
end Inner
#print axioms Inner.Word.rootEq
#print axioms Inner.Word.rootDrops

end IHMS2.Internal.Chart
