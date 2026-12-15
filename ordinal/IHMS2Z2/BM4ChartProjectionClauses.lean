import IHMS2Z2.BM4ChartGeometryClauses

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

def across (h : Nat) : Rule D := fun S z =>
  ∃ p q r a b x, S (O.track h p q a) ∧ O.active p h x ∧
    S (O.track h (O.point q x) r b) ∧ z = O.track h (O.point p x) r a

def upward (h : Nat) : Rule D := fun S z =>
  ∃ p q r a b, S (O.ready h p) ∧ S (O.track h p q a) ∧
    S (O.track (h+1) q r b) ∧ z = O.track (h+1) p r a

def bothBare (h : Nat) : Rule D := fun S z =>
  ∃ p q a u v, S (O.track h p q a) ∧ O.bare h p u ∧ O.bare h q v ∧ z = O.track h u v a

def through (h : Nat) : Rule D := fun S z =>
  ∃ p q r a b x u v, S (O.track h p q a) ∧ O.active p h x ∧
    O.bare h (O.point p x) u ∧ O.bare h (O.point q x) v ∧
    S (O.track h v r b) ∧ z = O.track h u r a

def undoBare (h i : Nat) : Rule D := fun S z =>
  ∃ p q r a x u v, O.bare h p q ∧ O.lt (O.root p) x ∧
    O.bare i (O.point p x) u ∧ O.bare i (O.point q x) v ∧
    S (O.track i v r a) ∧ z = O.track i u r a

def undoLift (h i : Nat) : Rule D := fun S z =>
  ∃ p q r a x u v, S (O.geo h p) ∧ S (O.ready h p) ∧ O.lift h p q ∧
    i ≤ h ∧ O.lt (O.root p) x ∧ ¬ O.rises p i (O.root p) x ∧
    O.bare i (O.point p x) u ∧ O.bare i (O.point q x) v ∧
    S (O.track i v r a) ∧ z = O.track i u r a

end Ops

variable {L : Ops Nat} {J : Ops (Num M)}
variable {x y z : Val fullModel B → Nat} {a b c : Val M B → Num M}

variable {t : Val fullModel B → Nat} {d : Val M B → Num M}
open Ops

theorem twinUp4 (v : Twin x a) :
    Twin (fun i : Val fullModel (N::N::N::N::B) => x (tl (tl (tl (tl i)))))
      (fun i : Val M (N::N::N::N::B) => a (tl (tl (tl (tl i))))) := v.up.up.up.up

theorem twinUp5 (v : Twin x a) :
    Twin (fun i : Val fullModel (N::N::N::N::N::B) => x (tl (tl (tl (tl (tl i))))))
      (fun i : Val M (N::N::N::N::N::B) => a (tl (tl (tl (tl (tl i)))))) := v.up.up.up.up.up

theorem twinUp6 (v : Twin x a) :
    Twin (fun i : Val fullModel (N::N::N::N::N::N::B) => x (tl (tl (tl (tl (tl (tl i)))))))
      (fun i : Val M (N::N::N::N::N::N::B) => a (tl (tl (tl (tl (tl (tl i))))))) := v.up.up.up.up.up.up

theorem twinUp7 (v : Twin x a) :
    Twin (fun i : Val fullModel (N::N::N::N::N::N::N::B) => x (tl (tl (tl (tl (tl (tl (tl i))))))))
      (fun i : Val M (N::N::N::N::N::N::N::B) => a (tl (tl (tl (tl (tl (tl (tl i)))))))) := v.up.up.up.up.up.up.up

theorem twinUp8 (v : Twin x a) :
    Twin (fun i : Val fullModel (N::N::N::N::N::N::N::N::B) => x (tl (tl (tl (tl (tl (tl (tl (tl i)))))))))
      (fun i : Val M (N::N::N::N::N::N::N::N::B) => a (tl (tl (tl (tl (tl (tl (tl (tl i))))))))) := v.up.up.up.up.up.up.up.up

macro "track_rule " e:ident ppSpace r:ident : tactic =>
  `(tactic| first
    | with_reducible apply Law.neg
    | with_reducible apply Rel2.app (Bridge.lt $e)
    | with_reducible apply Bridge.rises $e _
    | apply twinUp8 | apply twinUp7 | apply twinUp6 | apply twinUp5 | apply twinUp4
    | proof_rule $e $r)

set_option maxHeartbeats 650000

theorem Bridge.across (e : Bridge L J) (h) :
    Uniform (L.across h) (J.across h) := by
  intro P Q r B i' j k l m n u v t
  unfold Ops.across track
  repeat' track_rule e r

theorem Bridge.upward (e : Bridge L J) (h) :
    Uniform (L.upward h) (J.upward h) := by
  intro P Q r B i' j k l m n u v t
  unfold Ops.upward ready track
  repeat' track_rule e r

theorem Bridge.bothBare (e : Bridge L J) (h) :
    Uniform (L.bothBare h) (J.bothBare h) := by
  intro P Q r B i' j k l m n u v t
  unfold Ops.bothBare track
  repeat' track_rule e r

theorem Bridge.through (e : Bridge L J) (h) :
    Uniform (L.through h) (J.through h) := by
  intro P Q r B i' j k l m n u v t
  unfold Ops.through track
  repeat' track_rule e r

theorem Bridge.undoBare (e : Bridge L J) (h i) :
    Uniform (L.undoBare h i) (J.undoBare h i) := by
  intro P Q r B i' j k l m n u v t
  unfold Ops.undoBare track root
  repeat' track_rule e r

theorem Bridge.undoLift (e : Bridge L J) (h i) :
    Uniform (L.undoLift h i) (J.undoLift h i) := by
  intro P Q r B i' j k l m n u v t
  unfold Ops.undoLift track root geo ready
  repeat' track_rule e r

end Arithmetic
#print axioms Arithmetic.Bridge.through
#print axioms Arithmetic.Bridge.undoLift

end IHMS2.Internal.Chart
