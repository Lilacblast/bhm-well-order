import IHMS2Z2.BM4ChartNumberExpressions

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

/-- An extensional real with a program in the inner class. -/
structure SetOf (hM : Theory.Models M Z2) (X : Real M) where
  has : Num M → Prop
  named : ∃ c : OrdType hM, ∀ n, bit X c n ↔ has n

theorem SetOf.ext {U V : SetOf hM X} (a : ∀ n, U.has n ↔ V.has n) : U = V := by
  cases U
  cases V
  cases funext fun n => propext (a n)
  rfl

def decode (X : Real M) (c : OrdType hM) : SetOf hM X := ⟨bit X c,c,fun _ => Iff.rfl⟩

theorem nameOf (U : SetOf hM X) : ∃ c, decode X c = U := by
  obtain ⟨c,e⟩ := U.named
  exact ⟨c,SetOf.ext e⟩

theorem SetOf.ambient (U : SetOf hM X) : ∃ Y : Real M, ∀ n, member n Y ↔ U.has n := by
  obtain ⟨c,rfl⟩ := nameOf U
  exact Def.set (bitDef (defs (Arithmetic hM X)) c) hM

def SetExpr (X : Real M) (U : OrdType hM → SetOf hM X) :=
  ∀ {i f}, Var X i → NumExpr X f → Form X (fun v => (U (i v)).has (f v))

variable {U V : OrdType hM → SetOf hM X}

theorem SetExpr.decoded (a : Var X i) : SetExpr X (fun x => decode X (i x)) :=
  fun b c => NumExpr.bit c (a.comp b)

theorem SetExpr.const (Y : SetOf hM X) : SetExpr X (fun _ => Y) := by
  obtain ⟨c,rfl⟩ := nameOf Y
  exact decoded (param X c)

theorem SetExpr.pull (a : SetExpr X U) (b : Var X i) : SetExpr X (fun x => U (i x)) :=
  fun c d => a (b.comp c) d

theorem SetExpr.mem (a : SetExpr X U) (b : NumExpr X f) : Form X (fun v => (U v).has (f v)) :=
  a (input X) b

theorem SetExpr.eq (a : SetExpr X U) (b : SetExpr X V) : Form X (fun v => U v = V v) := by
  apply Scheme.congr (p := fun v => ∀ n, (U v).has n ↔ (V v).has n)
  · apply Form.allN
    have e : NumExpr (hM := hM) X (fun x => number (snd x)) := Var.number (input X).snd
    exact (a (input X).fst e).iff (b (input X).fst e)
  · intro x
    exact ⟨SetOf.ext,fun h => by rw [h];simp⟩

theorem Form.exS {F : OrdType hM → SetOf hM X → Prop}
    (s : Form X (fun v => F (fst v) (decode X (snd v)))) :
    Form X (fun x => ∃ y, F x y) := by
  apply (Scheme.existsO (F := fun x y => F x (decode X y)) s).congr
  intro x
  constructor
  · exact fun ⟨_,u⟩ => ⟨_,u⟩
  · rintro ⟨y,r⟩
    obtain ⟨i,rfl⟩ := nameOf y
    exact ⟨i,r⟩

theorem Form.allS {F : OrdType hM → SetOf hM X → Prop}
    (s : Form X (fun v => F (fst v) (decode X (snd v)))) :
    Form X (fun x => ∀ y, F x y) := by
  apply (Scheme.allO (F := fun x y => F x (decode X y)) s).congr
  intro x
  constructor
  · intro u y
    obtain ⟨i,rfl⟩ := nameOf y
    exact u i
  · exact fun u _ => u _

def Closed (hM : Theory.Models M Z2) (X : Real M) (p : Num M → Prop) :=
  Form (hM := hM) X (fun v => p (number v))

theorem Closed.make {p : Num M → Prop} (s : Closed hM X p) :
    ∃ U : SetOf hM X, ∀ n, U.has n ↔ p n := by
  obtain ⟨i,u⟩ := Scheme.comprehension s
  exact ⟨decode X i,fun n => by simpa only [number_nat,decode,bit] using u n⟩

theorem Closed.ambient {p : Num M → Prop} (s : Closed hM X p) : Def p := by
  have e : PredO (fun v : OrdType hM => p (number v)) := (show Form (hM := hM) X (fun v => p (number v)) from s).defined
  unfold Def
  apply D.congr (e (O.nat T.top))
  exact fun v => by dsimp only; rw [number_nat]

theorem retained (hM : Theory.Models M Z2) (X : Real M) :
    ∃ U : SetOf hM X, ∀ n, U.has n ↔ member n X :=
  Closed.make (NumExpr.oracle (NumExpr.decode X))

end Inner

#print axioms Inner.retained
#print axioms Inner.SetOf.ambient

end IHMS2.Internal.Chart
