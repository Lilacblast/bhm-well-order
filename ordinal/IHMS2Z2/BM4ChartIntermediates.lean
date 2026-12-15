import IHMS2Z2.BM4ChartMachine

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

variable {P : OrdType hM → Prop} {cut : OrdType hM} {C : OrdType hM → OrdType hM → Prop}

/-- For composition it suffices to choose one successful intermediate
    argument per choice of the five ordinal parameters. -/
def Adequate (E : Rel hM) (P : OrdType hM → Prop) :=
  ∀ {k p q x y}, P k → P p → P q → P x → P y →
    (∃ u, ol u k ∧ E p x u ∧ E q u y) → ∃ u, P u ∧ ol u k ∧ E p x u ∧ E q u y

theorem close (d : PredOOO E) : Can (fun P => Collapse.Paired P → Adequate E P) := by
  let t := fun a b u : OrdType hM => ol u (fst a) ∧ E (fst (snd a)) (fst b) u ∧ E (snd (snd a)) u (snd b)
  have s : PredOOO t := by
    intro B x y z i j k
    unfold t
    repeat' first | apply PredOOO.use d | chart_expr
  apply s.skolem.weaken
  intro P h r k p q x y a b c e f g
  obtain ⟨u,v,w⟩ := h (r.mpr ⟨a,r.mpr ⟨b,c⟩⟩) (r.mpr ⟨e,f⟩) (by simpa [t] using g)
  exact ⟨u,v,by simpa [t] using w⟩

theorem intermediate (h : MapHull P cut C) (g : Adequate E P)
    {k p q k' p' q' : OrdType hM}
    (r : C k k') (s : C p p') (t : C q q') (i : C x a) (j : C y b)
    (u : ∀ m n, C m n → (E p x m ↔ E p' a n))
    (v : ∀ m n, C m n → (E q m y ↔ E q' n b)) :
    (∃ w, ol w k ∧ E p x w ∧ E q w y) ↔ (∃ w, ol w k' ∧ E p' a w ∧ E q' w b) := by
  constructor
  · intro e
    obtain ⟨w,f,l,m,n⟩ := g (h.src r) (h.src s) (h.src t) (h.src i) (h.src j) e
    obtain ⟨w',c⟩ := h.forward f
    exact ⟨w',(h.lt c r).mp l,(u _ _ c).mp m,(v _ _ c).mp n⟩
  · rintro ⟨w,l,m,n⟩
    obtain ⟨w',c⟩ := h.back (l.trans (h.tgt r))
    exact ⟨w',(h.lt c r).mpr l,(u _ _ c).mpr m,(v _ _ c).mpr n⟩

theorem transportGate (h : MapHull P cut C) (g : Adequate E P) (f : Stable A)
    {t k p q t' k' p' q' : OrdType hM}
    (i : C x a) (j : C y b) (l : C z c)
    (t0 : C t t') (k0 : C k k') (p0 : C p p') (q0 : C q q')
    (ih : ∀ m, ol m z → ∀ {n r s r' s'}, C m n → C r r' → C s s' →
      (E m r s ↔ E n r' s')) :
    Gate A E z t k p q x y ↔ Gate A E c t' k' p' q' a b := by
  unfold Gate
  rw [←h.lt i l,←h.lt j l,←h.lt k0 l,←h.lt p0 l,←h.lt q0 l]
  by_cases e : (ol x z ∧ ol y z) ∧ ol k z ∧ ol p z ∧ ol q z
  · obtain ⟨⟨r,_⟩,_,u,v⟩ := e
    have comp := intermediate h g k0 p0 q0 i j
      (fun _ _ w => ih _ u p0 i w) (fun _ _ w => ih _ v q0 w j)
    unfold Body
    rw [h.tagTest t0 0,h.tagTest t0 1,h.tagTest t0 2,h.tagTest t0 3,h.tagTest t0 4,
      h.tagTest t0 5,f h p0 i j,ih _ u p0 i j,ih _ v q0 i j,ih _ u p0 j i,comp,ih _ r i j j]
  · exact ⟨fun a => (e ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1⟩).elim,
           fun a => (e ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1⟩).elim⟩

end Machine

#print axioms Machine.transportGate

end IHMS2.Internal.Chart
