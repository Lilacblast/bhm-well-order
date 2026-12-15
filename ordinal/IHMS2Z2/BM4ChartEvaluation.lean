import IHMS2Z2.BM4ChartRecursion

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
variable {J : Rel hM → Rel hM}

theorem Rule.equationAt (h : Rule J) (e : ExistsAt J x) (y z : OrdType hM) :
    Run J x y z ↔ J (Run J) x y z := by
  obtain ⟨f,r,t,g⟩ := e
  rw [←read_agree h g (ol.self _) y z,g x (ol.self _)]
  exact h.localEq fun i l => read_agree h g l.asymm

/-- Recursion along internal countable types. At x we write the result
    of applying J to the union of the preceding correct ledgers. No
    sequence of representatives or sequence of ledgers is required. -/
theorem Rule.cover (h : Rule J) : ∀ x, ExistsAt J x := by
  apply PredO.ind h.existsDef
  intro x ih
  let E := fun c a b => ¬ol x c ∧ J (Run J) c a b
  have d : PredOOO E := by
    intro B c a b u v w
    exact ((O.const x).lt u).not.and (h.effect h.runDef u v w)
  obtain ⟨t,l⟩ := larger x
  obtain ⟨f,r,g,k⟩ := write d t (by
    intro i j u a
    have m := l.left a.1
    have e := h.bound a.2
    exact ⟨m,e.1.trans m,e.2.trans m⟩)
  refine ⟨f,r,g,?_⟩
  intro c p y z
  rw [k]
  unfold E
  rw [and_iff_right p]
  apply h.localEq
  intro i s a b
  have n := s.right p
  rw [k]
  unfold E
  rw [and_iff_right n.asymm]
  exact h.equationAt (ih _ n) _ _

theorem Rule.equation (h : Rule J) (x y z : OrdType hM) :
    Run J x y z ↔ J (Run J) x y z := h.equationAt (h.cover x) y z

theorem Rule.unique (h : Rule J) (e : PredOOO E)
    (u : ∀ x y z, E x y z ↔ J E x y z) (x y z : OrdType hM) :
    E x y z ↔ Run J x y z :=
  agree h e h.runDef (a := x) (b := x) (fun i _ => u i) (fun i _ => h.equation i)
    x (ol.self _) (ol.self _) y z

end Ledger

#print axioms Ledger.Rule.equation
#print axioms Ledger.Rule.unique

end IHMS2.Internal.Chart
