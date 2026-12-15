import IHMS2Z2.BM4ChartPanelTransfer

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
open DiagramPairing (below_add_left_iff add_assoc)
variable {x y a b : Obj hM X} {s t i j k : Num M}
variable (D : Scale hM X)

def Cross (x y : Obj hM X) (s t : Num M) :=
  below s (len x) → below t (len y) ∧ D.le (item x s) (item y t)

def After (x y : Obj hM X) (s t : Num M) :=
  ∀ k, (∀ j, below j k → Cross D y x (plus t j) (plus s j)) →
    Cross D x y (plus s k) (plus t k)

theorem afterDef {u v : OrdType hM → Num M} (r : SetExpr X U) (e : SetExpr X V)
    (a : NumExpr X u) (b : NumExpr X v) :
    Form X (fun z => After D (U z) (V z) (u z) (v z)) := by
  unfold After Cross
  repeat' first | apply D.defn | apply lenDef | apply itemDef | code_rule

structure Piece (x : Obj hM X) (s : Num M) (a : Obj hM X) : Prop where
  fits : ∀ i, below i (len a) → below (plus s i) (len x)
  same : ∀ i, below i (len a) → item x (plus s i) = item a i

include hM in
theorem addStart (z : ∀ x : Num M, plus x (zero M) = x)
    (e : ¬ below i j) : ∃ k, i = plus j k := by
  rcases below_trichotomy hM i j with l|l|⟨d,q⟩
  · exact (e l).elim
  · exact ⟨_,l.trans (z j).symm⟩
  exact ⟨_,q.symm⟩

theorem After.beginning (z : ∀ x : Num M, plus x (zero M) = x)
    (p : ∀ i, below i s → Pad D i x y) (a : After D x y s s) :
    (lex D).le x y := by
  intro i r
  by_cases g : below i s
  · exact p i g
  obtain ⟨k,rfl⟩ := addStart (hM:=hM) z g
  exact a k (fun j l => r _ ((below_add_left_iff hM s j k).mpr l))

theorem After.endAt (z : ∀ x : Num M, plus x (zero M) = x)
    (e : s = len x) : After D x y s t := by
  intro k _ l
  change below (plus s k) (len x) at l
  rw [← e] at l
  have u := (below_add_left_iff hM s k (zero M)).mp
    (show below (plus s k) (plus s (zero M)) by rw [z];exact l)
  exact (below_zero hM k u).elim

theorem Piece.reversePrefix (p : Piece x s a) (q : Piece y t b)
    (u : ∀ j, below j k → Cross D y x (plus t j) (plus s j))
    (r : below i k) (l : below i (len a)) : Pad D i b a := by
  intro h
  have e := (u i r (q.fits i h)).2
  rw [p.same i l,q.same i h] at e
  exact ⟨l,e⟩

end Word
end Inner
#print axioms Inner.Word.afterDef
#print axioms Inner.Word.After.beginning
#print axioms Inner.Word.After.endAt
#print axioms Inner.Word.Piece.reversePrefix

end IHMS2.Internal.Chart
