import IHMS2Z2.BM4ChartHighRecovery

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

namespace Layer
open View (Local)
variable (D : Layer hM X) {A B C F Y Z : Obj hM X}

def Starts (x) := ∃ R, row R (zero M) = x ∧ Local D.actual R ∧ Seq.Thin D.obs.V R
def Reduced (x) := D.Starts x ∧ ∀ y, D.child x y → ¬D.Starts y

structure Top : Prop where
  closed : ∀ {x y}, D.actual x → D.child x y → D.actual y
  down : ∀ {x y}, D.actual x → D.child x y → ¬D.obs.V x y
  smaller : ∀ {x y}, D.actual x → D.child x y → below (D.obs.mass y) (D.obs.mass x)

theorem startsDef : Query D.Starts := by
  intro _ _
  unfold Starts Local
  repeat' first | apply D.actDef | apply Seq.thinDef D.obs.vDef | code_rule

theorem reducedDef : Query D.Reduced := by
  intro _ _
  unfold Reduced
  repeat' first | apply D.startsDef | apply D.childDef | code_rule

theorem startMem (t : D.Starts A) : D.actual A := by
  obtain ⟨F,rfl,s,_⟩ := t
  exact s _

theorem descTrans (e : ¬ D.obs.V A B) (l : ¬D.obs.V B C) : ¬ D.obs.V A C :=
  fun u => e (D.obs.vt u ((D.obs.cmp _ _).resolve_left l))

theorem smallerStart (t : D.Starts A) : ∃ y, D.Starts y ∧ ¬D.obs.V A y := by
  obtain ⟨F,rfl,m,b⟩ := t
  obtain ⟨G,g⟩ := tabulate (f := fun i => row F (succ i)) (by code_solve)
  refine ⟨_,⟨G,g _,fun i => by rw [g];exact m _,?_⟩,b _ _ (self_succ hM _)⟩
  intro i j l
  rw [g,g]
  exact b _ _ (succ_mono (hM := hM) l)

theorem nextReduced (r : D.Top) (t : D.Starts A) :
    ∃ y, D.Reduced y ∧ ¬D.obs.V A y := by
  obtain ⟨B,u,l⟩ := D.smallerStart t
  let p := fun n => ∃ x, D.Starts x ∧ ¬ D.obs.V A x ∧ D.obs.mass x = n
  have d : Closed hM X p := by
    unfold Closed p
    repeat' first | apply D.startsDef | apply D.obs.vDef | apply D.obs.massDef | code_rule
  obtain ⟨n,⟨C,w,v,e⟩,f⟩ := d.ambient.min hM ⟨_,B,u,l,rfl⟩
  refine ⟨C,⟨w,?_⟩,v⟩
  intro z a h
  have g := D.startMem w
  have y := r.smaller g a
  rw [e] at y
  exact f _ y ⟨z,h,D.descTrans v (r.down g a),rfl⟩

theorem top (t : D.Top) (r : D.Recover) : D.Sound := by
  intro F m b
  obtain ⟨A,a,_⟩ := D.nextReduced t (A := row F (zero M)) ⟨F,rfl,m,b⟩
  have d : Transition (fun _ x y => ¬D.obs.V x y) := fun _ u v => (D.obs.vDef u v).not
  have e : Invariant (fun _ => D.Reduced) := fun _ s => D.reducedDef s
  obtain ⟨G,_,w⟩ := dc (P := fun _ => D.Reduced) (L := fun _ x y => ¬D.obs.V x y)
    e d a (fun _ _ y => D.nextReduced t y.1)
  have h (i) := D.startMem (w i).1.1
  have child : Well D.obs.V (Images D.child G) := by
    intro Y s bad
    have actual (i) : D.actual (row Y i) := by
      obtain ⟨j,u⟩ := s i
      exact t.closed (h j) u
    obtain ⟨j,u⟩ := s (zero M)
    exact (w j).1.2 _ u ⟨Y,rfl,actual,bad⟩
  apply r G (fun i => D.inside (h i)) child
  intro i
  have c : Closed hM X (fun j => below i j → ¬D.obs.V (row G i) (row G j)) := by
    unfold Closed
    repeat' first | apply D.obs.vDef | code_rule
  apply c.ambient.ind hM
  · exact fun l => (below_zero hM _ l).elim
  intro j ih g
  rcases (below_succ hM i j).mp g with l|rfl
  · exact D.descTrans (ih l) (w j).2
  · exact (w _).2

end Layer

theorem layerInduction (layers : Nat → Layer hM X) (m : Nat)
    (base : (layers 0).Recover)
    (up : ∀ i, i < m → (layers i).Up (layers (i+1)))
    (down : ∀ i, i < m → (layers i).Down (layers (i+1)))
    (top : (layers m).Top) : (layers 0).Sound := by
  have recover (i) (le : i ≤ m) : (layers i).Recover := by
    induction i with
    | zero => exact base
    | succ i ih => exact Layer.up _ _ (up i le) (ih (Nat.le_of_succ_le le))
  have sound (n i) (eq : i+n = m) : (layers i).Sound := by
    induction n generalizing i with
    | zero =>
      subst m
      exact Layer.top _ top (recover _ (Nat.le_refl _))
    | succ n ih =>
      exact Layer.down _ _ (down i (by omega)) (recover i (by omega)) (ih (i+1) (by omega))
  exact sound m 0 (by omega)

end Inner
#print axioms Inner.Layer.top
#print axioms Inner.layerInduction

end IHMS2.Internal.Chart
