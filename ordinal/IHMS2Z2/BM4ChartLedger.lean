import IHMS2Z2.BM4ChartRequirements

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

open OP
variable {E D' : OrdType hM → OrdType hM → OrdType hM → Prop}

namespace Ledger

/-- A ternary relation on ordinal positions stored by three reals in M. -/
def Read (hM : Theory.Models M Z2) (f r g : Real M) (c a b : OrdType hM) :=
  ∃ z, Written hM f r g (zero M) z ∧ pack c (pack a b) = z

def Family (F : Val M B → OrdType hM → OrdType hM → OrdType hM → Prop) :=
  ∀ {G : SortContext sig} {p : Val M G → Val M B} {x y z : Val M G → OrdType hM},
    Shift p → R x → R y → R z → D (fun v => F (p v) (x v) (y v) (z v))

theorem Family.fixed (d : PredOOO E) : Family (fun _ : Val M B => E) :=
  fun _ a b c => d.use a b c

theorem Family.ledger {f r g : Val M B → Real M} (a : T f) (b : T r) (c : T g) :
    Family (fun v => Read hM (f v) (r v) (g v)) := by
  intro G p x y z s t u w
  have re : ∀ {k : Val M B → Real M}, T k → T (fun v => k (p v)) := by
    rintro _ ⟨_,e,k,l⟩
    obtain ⟨j,c⟩ := s
    refine ⟨_,e,k.rename (.map j (fun v => v)),fun v => ?_⟩
    dsimp only
    rw [Term.eval_rename,←l]
    exact congrArg (fun r => k.eval r) (Env.ext (fun x => c v x) (fun _ => rfl))
  have i := re a
  have j := re b
  have k := re c
  unfold Read
  apply D.exO
  apply D.and
  · exact D.written i.lift.lift.lift j.lift.lift.lift k.lift.lift.lift (T.const _) O.top
  · chart_eval

theorem readDef (f r g : Real M) : PredOOO (Read hM f r g) := by
  intro B x y z u v w
  exact Family.ledger (B := B) (T.const f) (T.const r) (T.const g) Shift.start u.graph v.graph w.graph

theorem boundPack (u : ol a c) (v : ol b c) : ol (pack a b) (pack c c) := by
  apply pack_lt.mpr
  left
  rw [diag]
  rcases peak_cases a b with e|e
  · rw [e];exact u
  · rw [e];exact v

theorem write (d : PredOOO E) (t : OrdType hM)
    (s : ∀ {x y z}, E x y z → ol x t ∧ ol y t ∧ ol z t) :
    ∃ f r g, ∀ x y z, Read hM f r g x y z ↔ E x y z := by
  let P := fun (_ : Num M) (x : OrdType hM) => E (fst x) (fst (snd x)) (snd (snd x))
  have u : PredNO P := by
    intro B x y i j
    unfold P
    apply PredOOO.use d <;> chart_eval
  let v := pack t t
  obtain ⟨f,r,g,k⟩ := u.write (pack v v)
  refine ⟨f,r,g,fun x y z => ?_⟩
  have e : P (zero M) (pack x (pack y z)) ↔ E x y z := by simp [P]
  constructor
  · rintro ⟨_,w,rfl⟩
    exact e.mp ((k _ _).mp w).1
  · intro h
    obtain ⟨i,j,l⟩ := s h
    exact ⟨_,(k _ _).mpr ⟨e.mpr h,boundPack (i.right (link t t).left) (boundPack j l)⟩,rfl⟩

end Ledger
#print axioms Ledger.write

end IHMS2.Internal.Chart
