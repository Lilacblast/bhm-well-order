import IHMS2Z2.BM4ChartStampOrder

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
variable (P Q : Coordinates hM X)

def EqualUntil (x y : Obj hM X) (k : Num M) :=
  ∀ i, below i k → (P.atPos i).Tie x y

theorem strict (A B : Obj hM X) :
    P.order.Lt A B ↔ ∃ k, P.EqualUntil A B k ∧ (P.atPos k).Lt A B := by
  constructor
  · intro h
    have v := P.order.ltToLe h
    have w : ∃ i, ¬ (P.atPos i).le B A := by
      apply Classical.byContradiction
      exact fun q => h fun i _ => Classical.byContradiction fun e => q ⟨i,e⟩
    have d : Closed hM X (fun i => ¬(P.atPos i).le B A) := by
      unfold Closed
      apply Scheme.not
      apply P.defn <;> code_solve
    obtain ⟨k,e,b⟩ := d.ambient.min hM w
    have p (i) (l : below i k) := Classical.byContradiction (b i l)
    exact ⟨k,fun i l => ⟨v i (fun j t => p j (below_trans hM t l)),p i l⟩,e⟩
  rintro ⟨k,b,e⟩ f
  exact e (f k (fun i l => (b i l).1))

theorem sendLt (h : P.order.Lt A B)
    (same : ∀ i, P.EqualUntil A B i → (P.atPos i).Tie A B → (Q.atPos i).Tie C D)
    (lt : ∀ i, P.EqualUntil A B i → (P.atPos i).Lt A B → (Q.atPos i).Lt C D) :
    Q.order.Lt C D := by
  obtain ⟨k,p,d⟩ := (P.strict _ _).mp h
  exact (Q.strict _ _).mpr ⟨k,fun i l => same i
    (fun j t => p j (below_trans hM t l)) (p i l),lt k p d⟩

end Coordinates

namespace Word
variable (S J : Scale hM X)

theorem strict (A B : Obj hM X) :
    (lex S).Lt A B ↔ ∃ k, (columns S).EqualUntil A B k ∧ ¬Pad S k B A :=
  (columns S).strict A B

theorem congrLE (p : ∀ i, (columns S).EqualUntil A B i →
    (Pad S i A B ↔ Pad J i C D) ∧ (Pad S i B A ↔ Pad J i D C)) :
    (lex S).le A B ↔ (lex J).le C D := by
  constructor
  · intro e
    apply Classical.byContradiction
    intro b
    obtain ⟨k,t,r⟩ := (strict J D C).mp b
    have m : Closed hM X (fun i => below i k ∧ ¬(padded S i).Tie A B) := by
      unfold Closed Scale.Tie
      change Form X (fun v => below (number v) k ∧ ¬(Pad S (number v) A B ∧ Pad S (number v) B A))
      repeat' first | apply padDef | code_rule
    have w : (columns S).EqualUntil A B k := by
      intro i l
      apply Classical.byContradiction
      intro y
      obtain ⟨j,⟨u,d⟩,g⟩ := m.ambient.min hM ⟨i,l,y⟩
      have z := p j (fun n v => Classical.byContradiction fun o =>
        g n v ⟨below_trans hM v u,o⟩)
      exact d ⟨z.1.mpr (t j u).2,z.2.mpr (t j u).1⟩
    exact r ((p k w).1.mp (e k (fun j l => (w j l).2)))
  intro e
  apply Classical.byContradiction
  intro b
  exact ((columns S).sendLt (columns J) (A := B) (B := A) (C := D) (D := C) b (fun i d l => by
      have r := p i (fun j v => ⟨(d j v).2,(d j v).1⟩)
      exact ⟨r.2.mp l.1,r.1.mp l.2⟩)
    (fun i d l u => l ((p i (fun j v => ⟨(d j v).2,(d j v).1⟩)).1.mpr u))) e

end Word
end Inner
#print axioms Inner.Coordinates.strict
#print axioms Inner.Word.congrLE

end IHMS2.Internal.Chart
