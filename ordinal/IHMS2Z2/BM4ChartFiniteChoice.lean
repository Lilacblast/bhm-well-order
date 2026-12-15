import IHMS2Z2.BM4ChartRootReading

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

theorem Seq.finiteMap {P : Num M → Obj hM X → Prop} {Q : Obj hM X → Prop}
    (d : Invariant P) (a : ∀ i x y, P i x → P i y → x = y)
    (n : Num M) (c : ∀ x, Q x → ∃ i, below i n ∧ P i x) :
    Seq.Bounded Q := by
  let L := fun i x => (∃ y, P i y) → P i x
  have v : Invariant L := by
    intro _ _ _ _
    unfold L
    repeat' first | apply d | code_rule
  have w (i) : ∃ x, L i x := by
    by_cases e : ∃ y, P i y
    · exact ⟨e.choose,fun _ => e.choose_spec⟩
    exact ⟨token hM X (zero M),fun f => (e f).elim⟩
  obtain ⟨C,h⟩ := chooseAll (P:=L) v w
  refine ⟨C,n,?_⟩
  intro x u
  obtain ⟨i,t,r⟩ := c x u
  exact ⟨i,t,a i _ _ (h i ⟨_,r⟩) r⟩

theorem Scale.finiteLeast (S : Scale hM X) {P : Obj hM X → Prop}
    (p : Query P) (u : Seq.Bounded P) (t : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → S.le x y := by
  obtain ⟨T,n,r⟩ := u
  obtain ⟨x,q⟩ := t
  let L := fun j => ∃ z, P z ∧ ∀ i, below i j → P (row T i) → S.le z (row T i)
  have g : Closed hM X L := by
    unfold Closed L
    repeat' first | apply p | apply S.defn | code_rule
  have v : ∀ j, L j := by
    apply g.ambient.ind hM
    · exact ⟨x,q,fun i h => (below_zero hM i h).elim⟩
    rintro j ⟨z,l,m⟩
    by_cases e : P (row T j) ∧ S.le (row T j) z
    · refine ⟨row T j,e.1,?_⟩
      intro i h a
      rcases (below_succ hM i j).mp h with b|rfl
      · exact S.tr e.2 (m i b a)
      exact S.refl _
    refine ⟨z,l,?_⟩
    intro i h a
    rcases (below_succ hM i j).mp h with b|rfl
    · exact m i b a
    exact (S.total _ _).resolve_right (fun t => e ⟨a,t⟩)
  obtain ⟨z,l,m⟩ := v n
  refine ⟨z,l,?_⟩
  intro y h
  obtain ⟨i,f,rfl⟩ := r y h
  exact m i f h

end Inner
#print axioms Inner.Seq.finiteMap
#print axioms Inner.Scale.finiteLeast

end IHMS2.Internal.Chart
