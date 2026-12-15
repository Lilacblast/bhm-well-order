import IHMS2Z2.BM4ChartSuffixReading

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

theorem plusGroup (hM : Theory.Models M Z2) (x y z : Num M) :
    plus (plus x y) z = plus x (plus y z) := DiagramPairing.add_assoc hM x y z

/-- When the second piece is longer the first word either ends or
    resumes with a letter strictly below that interior letter. -/
def Border (x y : Obj hM X) (s t : Num M) (a b : Obj hM X) :=
  below (len a) (len b) → below (plus s (len a)) (len x) →
    D.Lt (item x (plus s (len a))) (item y (plus t (len a)))

theorem After.prepend (z : ∀ x : Num M, plus x (zero M) = x)
    (p : Piece x s a) (q : Piece y t b)
    (v : (lex D).le a b) (c : Border D x y s t a b)
    (tail : After D x y (plus s (len a)) (plus t (len b))) :
    After D x y s t := by
  intro k r
  by_cases u : below k (len a)
  · have e : Pad D k a b := v k (fun j l =>
      Piece.reversePrefix D p q r l (below_trans hM l u))
    have f := e u
    intro _
    rw [p.same k u,q.same k f.1]
    exact ⟨q.fits k f.1,f.2⟩
  have lm : ∀ j, below j (len a) → below j k := by
    intro j l
    rcases below_trichotomy hM k (len a) with e|e|e
    · exact (u e).elim
    · exact e.symm ▸ l
    exact below_trans hM l e
  rcases below_trichotomy hM (len a) (len b) with l|l|l
  · have y₁ := q.fits _ l
    rcases below_trichotomy hM k (len a) with e|e|e
    · exact (u e).elim
    · subst k
      intro h
      exact ⟨y₁,(D.total _ _).resolve_right (c l h)⟩
    have h := r _ e y₁
    exact (c l h.1 h.2).elim
  · obtain ⟨i,rfl⟩ := addStart (hM:=hM) z u
    rw [← l] at tail
    rw [← plusGroup hM,← plusGroup hM]
    apply tail
    intro j h
    rw [plusGroup hM,plusGroup hM]
    exact r _ ((below_add_left_iff hM _ _ _).mpr h)
  have e : Pad D (len b) a b := v _ (fun j f =>
    Piece.reversePrefix D p q r (lm _ (below_trans hM f l)) (below_trans hM f l))
  exact (below_irrefl hM _ (e l).1).elim

end Word
end Inner
#print axioms Inner.Word.After.prepend

end IHMS2.Internal.Chart
