import IHMS2Z2.BM4ChartFirstMismatch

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

noncomputable def kind (x : Obj hM X) := read (left x)
noncomputable def name (x : Obj hM X) := left (right x)
noncomputable def payload (x : Obj hM X) := read (right (right x))

noncomputable def field (j : Num M) (s : Obj hM X) (n : Num M) :=
  couple (token hM X j) (couple s (token hM X n))

@[simp] theorem kind_field (j : Num M) (s : Obj hM X) (n : Num M) : kind (field j s n) = j := by
  simp [kind,field]
@[simp] theorem name_field (j : Num M) (s : Obj hM X) (n : Num M) : name (field j s n) = s := by
  simp [name,field]
@[simp] theorem payload_field (j : Num M) (s : Obj hM X) (n : Num M) :
    payload (field j s n) = n := by simp [payload,field]

noncomputable def alphabet (J : Scale hM X) :=
  ((Scale.natural hM X).pull left (by intro _ _;repeat' pair_rule)).lex
    ((J.pull name (by intro _ _;unfold name;repeat' pair_rule)).lex
      ((Scale.natural hM X).pull (fun x => right (right x)) (by intro _ _;repeat' pair_rule)))

theorem whole (J : Scale hM X) (h : Whole J.le) : Whole (alphabet J).le :=
  Scale.lexWhole _ _ ((Scale.natural hM X).pullWhole (Scale.naturalWhole hM X) _)
    (Scale.lexWhole _ _ (J.pullWhole h (by intro _ _;unfold name;repeat' pair_rule)) ((Scale.natural hM X).pullWhole
      (Scale.naturalWhole hM X) (by intro _ _;repeat' pair_rule)))

noncomputable def localOrder (hM : Theory.Models M Z2) (X : Real M) :=
  alphabet (Scale.natural hM X)

noncomputable def order (hM : Theory.Models M Z2) (X : Real M) := alphabet (Tape.stamps hM X)

theorem bounded (hM : Theory.Models M Z2) (X : Real M) :
    Whole (order hM X).le := whole _ (Tape.stampWell hM X)

theorem describe (J : Scale hM X) (A B : Obj hM X) :
    (alphabet J).le A B ↔
    below (kind A) (succ (kind B)) ∧ (below (kind B) (succ (kind A)) →
      J.le (name A) (name B) ∧ (J.le (name B) (name A) →
      below (payload A) (succ (payload B)))) := Iff.rfl

theorem compare (J : Scale hM X) (A B : Obj hM X) :
    (alphabet J).le A B ↔
    below (kind A) (kind B) ∨ kind A = kind B ∧
      (J.Lt (name A) (name B) ∨ J.Tie (name A) (name B) ∧
      below (payload A) (succ (payload B))) := by
  rw [describe,below_succ hM,below_succ hM]
  constructor
  · rintro ⟨l|e,z⟩
    · exact .inl l
    have r := z (.inr e.symm)
    by_cases t : J.le (name B) (name A)
    · exact .inr ⟨e,.inr ⟨⟨r.1,t⟩,r.2 t⟩⟩
    exact .inr ⟨e,.inl t⟩
  rintro (l|⟨e,l|⟨a,b⟩⟩)
  · exact ⟨.inl l,fun d => False.elim (d.elim (fun v => below_irrefl hM _ (below_trans hM l v))
      (fun v => below_ne hM l v.symm))⟩
  · exact ⟨.inr e,fun _ => ⟨J.ltToLe l,fun a => (l a).elim⟩⟩
  exact ⟨.inr e,fun _ => ⟨a.1,fun _ => b⟩⟩

theorem tie (A B : Obj hM X) :
    (order hM X).Tie A B ↔ kind A = kind B ∧ name A = name B ∧ payload A = payload B := by
  have symm (a b : Num M) (u : below a (succ b)) (v : below b (succ a)) : a = b := by
    rcases (below_succ hM _ _).mp u with u|u
    · rcases (below_succ hM _ _).mp v with v|v
      · exact (below_irrefl hM _ (below_trans hM u v)).elim
      exact v.symm
    exact u
  unfold Scale.Tie order
  rw [describe,describe]
  constructor
  · rintro ⟨⟨l,a⟩,⟨r,b⟩⟩
    have x := a r
    have y := b l
    exact ⟨symm _ _ l r,Tape.stampTie.mp ⟨x.1,y.1⟩,symm _ _ (x.2 y.1) (y.2 x.1)⟩
  rintro ⟨a,b,c⟩
  rw [a,b,c]
  exact ⟨⟨self_succ hM _,fun _ => ⟨(Tape.stamps hM X).refl _,fun _ => self_succ hM _⟩⟩,
    ⟨self_succ hM _,fun _ => ⟨(Tape.stamps hM X).refl _,fun _ => self_succ hM _⟩⟩⟩

end Letter
end Inner
#print axioms Inner.Letter.tie
#print axioms Inner.Letter.bounded

end IHMS2.Internal.Chart
