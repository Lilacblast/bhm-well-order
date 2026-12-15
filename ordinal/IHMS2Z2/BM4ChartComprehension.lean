import IHMS2Z2.BM4ChartFormulas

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

namespace Machine
open Ledger
variable {A : Rel hM}

variable {f g : OrdType hM → OrdType hM}
variable {p r : OrdType hM → Prop}

theorem underArg (d : PredO p) {x : Val M B → OrdType hM} (a : R x) :
    D (fun v => p (x v)) :=
  R.use (p := fun _ => p) a fun _ j => d j

variable [Oracle A]

theorem Scheme.ex (s : Scheme A p) : Scheme A (fun x => ∃ y, p (pack x y)) := by
  have d : PredOOO (fun x _ y : OrdType hM => p (pack x y)) := by
    intro B x _ y u _ v
    apply underArg s.defined
    chart_eval
  obtain ⟨K,u,e⟩ := s.code
  refine ⟨?_,_,u.and d.skolem,?_⟩
  · intro B x c
    apply D.exO
    apply underArg s.defined
    chart_eval
  rintro P q C h ⟨m,n⟩
  obtain ⟨r,t,w⟩ := e h m
  refine ⟨fun x => ∃ y, ol y q ∧ r (pack x y),?_,?_⟩
  · apply (On.comp (defs A) (On.rev (defs A) (On.left (prim A))) t).change
    intro x lx y _
    constructor
    · rintro ⟨z,a,k,v⟩
      refine ⟨snd z,a.left (parts _).right,?_⟩
      rw [←k,rebuild]
      exact v
    · rintro ⟨z,a,v⟩
      exact ⟨_,h.xpair lx a,first x z,v⟩
  · intro x y i
    constructor
    · intro a
      obtain ⟨z,f,g⟩ := n (h.src i) (h.src i) a
      obtain ⟨v,b⟩ := h.forward f
      exact ⟨_,h.tgt b,(w (h.mkPair i b)).mp g⟩
    · rintro ⟨z,l,a⟩
      obtain ⟨_,b⟩ := h.back l
      exact ⟨_,(w (h.mkPair i b)).mpr a⟩

theorem Scheme.existsO {F : OrdType hM → OrdType hM → Prop}
    (s : Scheme A (fun t => F (fst t) (snd t))) : Scheme A (fun x => ∃ y, F x y) := by
  apply s.ex.congr
  intro x
  simp

theorem Scheme.allO {F : OrdType hM → OrdType hM → Prop}
    (s : Scheme A (fun t => F (fst t) (snd t))) : Scheme A (fun x => ∀ y, F x y) := by
  apply (Scheme.existsO (F := fun x y => ¬F x y) s.not).not.congr
  intro x
  simp

theorem Scheme.imp (a : Scheme A p) (b : Scheme A r) : Scheme A (fun x => p x → r x) := by
  apply (a.and b.not).not.congr
  intro x
  simp

theorem Scheme.or (a : Scheme A p) (b : Scheme A r) : Scheme A (fun x => p x ∨ r x) := by
  apply (a.not.and b.not).not.congr
  intro x
  exact ⟨fun e => Classical.byContradiction fun n => e ⟨fun w => n (.inl w),fun w => n (.inr w)⟩,
    fun e h => e.elim h.1 h.2⟩

theorem Scheme.iff (a : Scheme A p) (b : Scheme A r) : Scheme A (fun x => p x ↔ r x) :=
  ((a.imp b).and (b.imp a)).congr fun _ => ⟨fun t => ⟨t.1,t.2⟩,fun t => ⟨t.mp,t.mpr⟩⟩

/-- Comprehension with ordinal quantifiers. A single program answers every
    number query, even if the original predicate quantified over all codes. -/
theorem Scheme.comprehension (s : Scheme A p) :
    ∃ c, ∀ n, Bit (Base A) c n ↔ p (natO hM n) := by
  obtain ⟨K,d,m⟩ := s.code
  obtain ⟨P,q,C,h,g⟩ := reflection (defs A) (baseStable (Oracle.stable (A := A))) d
  obtain ⟨r,⟨c,e⟩,w⟩ := m h g
  refine ⟨c,fun n => ?_⟩
  have l := h.num n
  exact (e _ (h.tgt l) _ (h.tgt l)).trans (w l).symm

end Machine

#print axioms Machine.Scheme.ex
#print axioms Machine.Scheme.comprehension

end IHMS2.Internal.Chart
