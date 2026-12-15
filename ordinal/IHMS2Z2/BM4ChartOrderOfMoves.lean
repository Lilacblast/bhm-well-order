import IHMS2Z2.BM4ChartFieldOrder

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

/-- At an active nonroot field the three intervals are the old marks,
    the numbers through the base, and the strict upper tail. -/
inductive Raised (s : Obj hM X) (a : Num M) : Obj hM X → Obj hM X → Prop
  | old (t : Obj hM X) (n : Num M) (l : (Tape.stamps hM X).Lt t s) : Raised s a (mark t n) (mark t n)
  | freeze (n : Num M) (l : below n (succ a)) : Raised s a (num hM X n) (mark s n)
  | keep (n : Num M) (l : below a (plus a n)) : Raised s a (num hM X (plus a n)) (num hM X n)

theorem lower (hM : Theory.Models M Z2) (l : below n (succ m)) (u : below m i') :
    below n i' :=
  ((below_succ hM _ _).mp l).elim (fun e => below_trans hM e u) (fun e => e.symm ▸ u)

theorem Raised.reflect (p : Raised s n A C) (q : Raised s n B D) :
    (order hM X).le A B ↔ (order hM X).le C D := by
  have gt {x y z w : Obj hM X} (a : (order hM X).Lt x y) (b : (order hM X).Lt z w) :
      (order hM X).le x y ↔ (order hM X).le z w :=
    iff_of_true ((order hM X).ltToLe a) ((order hM X).ltToLe b)
  cases p with
  | old t i l =>
    cases q with
    | old => exact Iff.rfl
    | freeze j _ => exact gt (markNum _ _ _) (markLt l i j)
    | keep => exact gt (markNum _ _ _) (markNum _ _ _)
  | freeze i l =>
    cases q with
    | old t j u => exact iff_of_false (markNum _ _ _) (markLt u j i)
    | freeze j _ => exact (bare s i j).symm
    | keep j u => exact gt (numLT hM X (lower hM l u)) (markNum _ _ _)
  | keep i l =>
    cases q with
    | old => exact iff_of_false (markNum _ _ _) (markNum _ _ _)
    | freeze j u => exact iff_of_false (numLT hM X (lower hM u l)) (markNum _ _ _)
    | keep j _ => exact addLE hM X n i j

def Aligned (s : Obj hM X) (n : Num M) (A B C D : Obj hM X) :=
  A = C ∧ B = D ∨ A = B ∧ C = D ∨ Raised s n A C ∧ Raised s n B D

theorem Aligned.reflect (l : Aligned s n A B C D) :
    (order hM X).le A B ↔ (order hM X).le C D := by
  rcases l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨p,q⟩
  · exact Iff.rfl
  · exact iff_of_true ((order hM X).refl _) ((order hM X).refl _)
  exact p.reflect q

theorem Aligned.swap (l : Aligned s n A B C D) : Aligned s n B A D C := by
  rcases l with ⟨e,f⟩|⟨e,f⟩|⟨e,f⟩
  · exact .inl ⟨f,e⟩
  · exact .inr (.inl ⟨e.symm,f.symm⟩)
  exact .inr (.inr ⟨f,e⟩)

open Word in
theorem alignedWords (p : len C = len A) (q : len D = len B)
    (h : ∀ i, (columns (order hM X)).EqualUntil A B i → below i (len A) → below i (len B) →
      Aligned s n (item A i) (item B i) (item C i) (item D i)) :
    (lex (order hM X)).le A B ↔ (lex (order hM X)).le C D := by
  apply congrLE
  intro i e
  unfold Pad
  rw [p,q]
  exact ⟨⟨fun t a => ⟨(t a).1,(h i e a (t a).1).reflect.mp (t a).2⟩,
    fun t a => ⟨(t a).1,(h i e a (t a).1).reflect.mpr (t a).2⟩⟩,
    ⟨fun t b => ⟨(t b).1,(h i e (t b).1 b).swap.reflect.mp (t b).2⟩,
    fun t b => ⟨(t b).1,(h i e (t b).1 b).swap.reflect.mpr (t b).2⟩⟩⟩

end Letter
end Inner
#print axioms Inner.Letter.Raised.reflect
#print axioms Inner.Letter.alignedWords

end IHMS2.Internal.Chart
