import IHMS2Z2.BM4ChartInnerModel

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

theorem SetExpr.ofMem (s : Form X (fun v => (U (fst v)).has (number (snd v)))) :
    SetExpr X U := by
  intro i f c d
  apply Scheme.congr (p := fun v => (U (i v)).has (number (natO hM (f v))))
  · apply NumExpr.use d (P := fun v x => (U (i v)).has (number x))
    apply (s.pull ((c.comp (input X).fst).pack (input X).snd)).congr
    intro x
    simp
  · intro v
    rw [number_nat]

theorem NumExpr.ofGraph (s : Form X (fun v => f (fst v) = number (snd v))) :
    NumExpr X f := by
  intro i j a b
  apply ((Var.numbers b).and (s.pull (a.pack b))).congr
  intro v
  rw [first,second]
  constructor
  · rintro ⟨⟨n,h⟩,e⟩
    rw [e,h,number_nat]
  · intro e
    exact ⟨⟨_,e⟩,by rw [e,number_nat]⟩

theorem formExists (s : Form X p) (e : ∃ x, p x) :
    ∃ x, p x ∧ ∀ y, ol y x → ¬p y := PredO.min s.defined e

theorem realize {P : OrdType hM → Num M → Prop}
    (s : Form X (fun v => P (fst v) (number (snd v)))) :
    ∃ U : OrdType hM → SetOf hM X, SetExpr X U ∧ ∀ v n, (U v).has n ↔ P v n := by
  have a (x : OrdType hM) : ∃ V : SetOf hM X, ∀ n, V.has n ↔ P x n := by
    apply Closed.make
    apply (s.pull ((param X x).pack (input X))).congr
    intro y
    simp
  let U := fun v => Classical.choose (a v)
  have e (v n) : (U v).has n ↔ P v n := Classical.choose_spec (a v) n
  exact ⟨U,SetExpr.ofMem (s.congr fun v => (e _ _).symm),e⟩

macro "inner_atom" : tactic => `(tactic|
  first
    | assumption
    | apply input
    | apply param
    | apply Arg.fst
    | apply Arg.snd
    | apply Arg.pack
    | apply NumExpr.const
    | apply Var.number
    | apply NumExpr.succ
    | apply NumExpr.plus
    | apply NumExpr.times
    | apply NumExpr.pair
    | apply SetExpr.const
    | apply SetExpr.decoded
    | apply SetExpr.mem
    | apply NumExpr.oracle
    | apply NumExpr.bit
    | apply NumExpr.eq
    | apply NumExpr.lt
    | apply SetExpr.eq
    | apply Arg.eq
    | apply Arg.lt
    | apply Scheme.and
    | apply Scheme.or
    | apply Scheme.iff
    | apply Scheme.not
    | apply Scheme.imp
    | apply Form.exN
    | apply Form.allN
    | apply Form.exS
    | apply Form.allS
    | apply Scheme.existsO
    | apply Scheme.allO
    | apply Form.truth
    | apply Form.false)

macro "inner_form" : tactic => `(tactic| repeat' inner_atom)

theorem SetExpr.obtainName (a : SetExpr X U) (b : Var X i) :
    Form X (fun v => decode X (i v) = U v) :=
  SetExpr.eq (SetExpr.decoded b) a

end Inner
#print axioms Inner.realize

end IHMS2.Internal.Chart
