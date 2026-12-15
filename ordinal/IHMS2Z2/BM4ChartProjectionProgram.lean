import IHMS2Z2.BM4ChartProjectionClauses

namespace IHMS2.Internal.Chart

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4
open DiagramFormula (N S NT ST)
open Z2BM4.DiagramColumns (Num Real member column below pair zero succ)
open Z2BM4.DiagramPairing (below_trans below_irrefl below_trichotomy)
variable {M : Structure.{0,0,0,0} sig} {B F G : SortContext sig} {s t : sig.SortSymbol}

namespace Arithmetic
open Mirror FiniteRules
variable {D : Type}

namespace Ops
variable (O : Ops D)

def part (h i : Nat) : Rule D := fun S z => O.undoBare h i S z ∨ O.undoLift h i S z

def stage (w : Nat) (I : D → Prop) (h : Nat) : Rule D := fun S z =>
  O.fromSource w h I S z ∨ O.fromGeo h S z ∨ O.fromReady h S z ∨
  O.fromLift h S z ∨ O.across h S z ∨ O.upward h S z ∨
  O.bothBare h S z ∨ O.through h S z ∨
  anyRow h (fun i => O.part h i S z)

def rules (w : Nat) (I : D → Prop) : Rule D := fun S z =>
  anyRow w (fun h => O.stage w I h S z)

end Ops

variable {L : Ops Nat} {J : Ops (Num M)}
variable {x y z : Val fullModel B → Nat} {a b c : Val M B → Num M}

variable {t : Val fullModel B → Nat} {d : Val M B → Num M}
open Ops

variable {I : Nat → Prop} {Y : Num M → Prop} {w h i : Nat}

theorem local0 (O : Ops D) (w h) (I : D → Prop) : LocalRule (O.fromSource w h I) := by
  intro z
  unfold Ops.fromSource
  repeat' support_rule

theorem local1 (O : Ops D) (h) : LocalRule (O.fromGeo h) := by
  intro z
  unfold Ops.fromGeo
  repeat' support_rule

theorem local2 (O : Ops D) (h) : LocalRule (O.fromReady h) := by
  intro z
  unfold Ops.fromReady
  repeat' support_rule

theorem local3 (O : Ops D) (h) : LocalRule (O.fromLift h) := by
  intro z
  unfold Ops.fromLift
  repeat' support_rule

theorem local4 (O : Ops D) (h) : LocalRule (O.across h) := by
  intro z
  unfold Ops.across
  repeat' support_rule

theorem local5 (O : Ops D) (h) : LocalRule (O.upward h) := by
  intro z
  unfold Ops.upward
  repeat' support_rule

theorem local6 (O : Ops D) (h) : LocalRule (O.bothBare h) := by
  intro z
  unfold Ops.bothBare
  repeat' support_rule

theorem local7 (O : Ops D) (h) : LocalRule (O.through h) := by
  intro z
  unfold Ops.through
  repeat' support_rule

theorem local8 (O : Ops D) (h i) : LocalRule (O.undoBare h i) := by
  intro z
  unfold Ops.undoBare
  repeat' support_rule

theorem local9 (O : Ops D) (h i) : LocalRule (O.undoLift h i) := by
  intro z
  unfold Ops.undoLift
  repeat' support_rule

theorem rowLocal {P : Nat → (D → Prop) → Prop} {w} (f : ∀ h, Supported (P h)) :
    Supported (fun S => anyRow w (fun h => P h S)) := by
  unfold anyRow
  apply Supported.witness
  intro h
  exact (Supported.test _).both (f h)

theorem finiteRules (O : Ops D) (w : Nat) (I : D → Prop) : LocalRule (O.rules w I) := by
  intro z
  apply rowLocal (P := fun h S => O.stage w I h S z)
  intro h
  unfold Ops.stage
  refine (local0 O w h I z).either ((local1 O h z).either ((local2 O h z).either
    ((local3 O h z).either ((local4 O h z).either ((local5 O h z).either
    ((local6 O h z).either ((local7 O h z).either ?_)))))))
  exact rowLocal (P := fun i S => O.part h i S z)
    (fun i => (local8 O h i z).either (local9 O h i z))

theorem Bridge.program (e : Bridge L J) (d : Rel1 I Y) (w) :
    Uniform (L.rules w I) (J.rules w Y) := by
  intro P Q r B i j k l m n u v t
  unfold Ops.rules
  apply rowsLaw
  intro h
  unfold Ops.stage
  refine (e.fromSource d w h r u v t).or ((e.fromGeo h r u v t).or ((e.fromReady h r u v t).or
    ((e.fromLift h r u v t).or ((e.across h r u v t).or ((e.upward h r u v t).or
      ((e.bothBare h r u v t).or ((e.through h r u v t).or ?_)))))))
  apply rowsLaw
  intro a
  exact (e.undoBare h a r u v t).or (e.undoLift h a r u v t)

end Arithmetic
#print axioms Arithmetic.finiteRules
#print axioms Arithmetic.Bridge.program

end IHMS2.Internal.Chart
