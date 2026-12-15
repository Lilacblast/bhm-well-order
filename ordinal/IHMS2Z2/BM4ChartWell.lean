import IHMS2Z2.BM4ChartSameLabel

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

variable {A B C : Obj hM X → Prop}
variable {E H : Obj hM X → Obj hM X → Prop}
variable {F Y Z : Obj hM X}


theorem Seq.thinDef (e : Binary E) : Query (Seq.Thin E) := by
  intro _ _
  unfold Seq.Thin
  repeat' first | apply e | code_rule

theorem Well.mono (a : Well E A) (s : ∀ x, B x → A x) : Well E B :=
  fun F m => a F (fun i => s _ (m i))

theorem Well.change (a : Well E A) (s : ∀ x y, A x → A y → E x y → H x y) : Well H A :=
  fun F m b => a F m (fun i j l e => b i j l (s _ _ (m i) (m j) e))

theorem Well.union (a : Well E A) (b : Well E B) (d : Query A) :
    Well E (fun x => A x ∨ B x) := by
  intro F m g
  have r : Closed hM X (fun i => A (row F i)) := by
    unfold Closed
    apply d;code_solve
  obtain ⟨T,t,e⟩ := Seq.split r
  obtain ⟨G,w⟩ := subseq F T
  have z : Seq.Thin E G := by intro i j l;rw [w,w];exact g _ _ (t _ _ l)
  rcases e with u|u
  · exact a G (fun i => by rw [w];exact u _) z
  exact b G (fun i => by rw [w];exact (m _).resolve_left (u i)) z

theorem Well.empty (E : Obj hM X → Obj hM X → Prop) : Well E (fun _ => False) :=
  fun _ m => (m (zero M)).elim

theorem wellByFamily (e : Binary E) (d : Binary H) :
    Query (fun x => Well E (H x)) := by
  intro _ _
  unfold Well
  repeat' first | apply Seq.thinDef e | apply d | code_rule

theorem tailStream (hM : Theory.Models M Z2) (X : Real M) (n : Num M) :
    ∃ T : Obj hM X, Inc T ∧ ∀ i, below n (get T i) := by
  have w : Closed hM X (fun j => below n j) := by unfold Closed;code_solve
  exact thin w (fun i => Limits.above hM i n)

theorem Seq.Thin.sub (g : Seq.Thin E F) (s : Inc R)
    (w : ∀ i, row T i = row F (get R i)) : Seq.Thin E T := by
  intro i j l
  rw [w,w]
  exact g _ _ (s _ _ l)

end Inner
#print axioms Inner.Well.union
#print axioms Inner.wellByFamily

end IHMS2.Internal.Chart
