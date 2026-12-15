import IHMS2Z2.BM4ChartBoardWord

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

def agree (A B : Obj hM X) (k : Num M) := ∀ i, below i k → D.Tie (item A i) (item B i)

theorem splitLt (A B : Obj hM X) :
    (lex D).Lt A B ↔
      (below (len A) (len B) ∧ agree D A B (len A)) ∨
      ∃ k, below k (len A) ∧ below k (len B) ∧ agree D A B k ∧
        D.Lt (item A k) (item B k) := by
  rw [strict]
  constructor
  · rintro ⟨k,s,u⟩
    have h : below k (len B) :=
      Classical.byContradiction (fun v => u fun z => (v z).elim)
    have r (i) (l : below i k) : below i (len A) ∧ D.Tie (item A i) (item B i) := by
      have p := (s i l).2 (below_trans hM l h)
      exact ⟨p.1,((s i l).1 p.1).2,p.2⟩
    rcases below_trichotomy hM k (len A) with l|l|l
    · exact .inr ⟨k,l,h,fun i a => (r i a).2,fun c => u (fun _ => ⟨l,c⟩)⟩
    · subst k
      exact .inl ⟨h,fun i a => (r i a).2⟩
    exact (below_irrefl hM _ (r _ l).1).elim
  have eq (k : Num M) (l : ∀ i, below i k → below i (len A))
      (r : ∀ i, below i k → below i (len B)) (a : agree D A B k) :
      (columns D).EqualUntil A B k := fun i u =>
    ⟨fun _ => ⟨r i u,(a i u).1⟩,fun _ => ⟨l i u,(a i u).2⟩⟩
  rintro (⟨l,a⟩|⟨k,l,r,a,v⟩)
  · exact ⟨len A,eq _ (fun _ t => t) (fun _ t => below_trans hM t l) a,
      fun e => below_irrefl hM _ (e l).1⟩
  exact ⟨k,eq _ (fun _ t => below_trans hM t l) (fun _ t => below_trans hM t r) a,
    fun e => v (e r).2⟩

end Word
end Inner
#print axioms Inner.Word.splitLt

end IHMS2.Internal.Chart
