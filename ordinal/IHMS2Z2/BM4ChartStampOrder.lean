import IHMS2Z2.BM4ChartTicketExtension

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

namespace Tape
open scoped Classical
variable {P Q R s t a b c : Obj hM X}

noncomputable def stamps (hM : Theory.Models M Z2) (X : Real M) : Scale hM X :=
  ((Scale.names hM X).pull left (by intro _ _;repeat' pair_rule)).lex (Scale.names hM X)

theorem stampWell (hM : Theory.Models M Z2) (X : Real M) : Whole (stamps hM X).le :=
  Scale.lexWhole _ _ ((Scale.names hM X).pullWhole (Scale.namesWhole hM X) _)
    (Scale.namesWhole hM X)

theorem stampStrict (l : Before (left A) (left B)) : (stamps hM X).Lt A B := by
  rintro ⟨e,_⟩
  rcases e with f|f
  · exact l.ne f.symm
  exact Before.irrefl _ (l.trans f)

theorem stampTie : (stamps hM X).Tie A B ↔ A = B := by
  refine ⟨fun e => ?_,by rintro rfl;exact ⟨(stamps hM X).refl _,(stamps hM X).refl _⟩⟩
  rcases e.1.2 e.2.1 with l|l
  · exact l
  rcases e.2.2 e.1.1 with d|d
  · exact d.symm
  exact (Before.irrefl _ (l.trans d)).elim

theorem numericLE {i j : Num M} : (Scale.natural hM X).le (token hM X i) (token hM X j)
    ↔ below i j ∨ i = j := by
  change below (read _) (succ (read _)) ↔ _
  rw [read_token,read_token,below_succ hM]

theorem Good.readLE (d : Good P) (u : below n (count P)) (v : below m (count P)) :
    (stamps hM X).le (slot P n) (slot P m) ↔ below n m ∨ n = m := by
  rcases below_trichotomy hM n m with l|rfl|l
  · exact iff_of_true ((stamps hM X).ltToLe (stampStrict (d.2.2 _ _ l v))) (.inl l)
  · exact iff_of_true ((stamps hM X).refl _) (.inr rfl)
  exact iff_of_false (stampStrict (d.2.2 _ _ l u)) (fun e =>
    e.elim (fun r => below_irrefl hM _ (below_trans hM l r))
      (fun t => below_ne hM l t.symm))

theorem common {R : Obj hM X} (g : Good R) (a : Prefix P R) (b : Prefix Q R)
    (u : below n (count P)) (v : below m (count Q)) :
    (stamps hM X).le (slot P n) (slot Q m) ↔
    (Scale.natural hM X).le (token hM X n) (token hM X m) := by
  rw [←a.2 _ u,←b.2 _ v,numericLE,g.readLE (a.within u) (b.within v)]

theorem cutSlot (g : Good P) (v : below n (count P)) (s : Obj hM X) (b : Obj hM X)
    (a : Before (bound P) (left s)) (t : Before (left s) b) (r : Rank b) :
    (stamps hM X).Lt (slot (push P s b) n) s := by
  have h := g.push a t r
  have d := h.2.2 _ _ v (by rw [count_push];exact self_succ hM _)
  rw [key,key,pushed] at d
  exact stampStrict d

end Tape
end Inner
#print axioms Inner.Tape.common
#print axioms Inner.Tape.stampWell

end IHMS2.Internal.Chart
