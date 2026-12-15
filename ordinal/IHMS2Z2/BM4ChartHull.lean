import IHMS2Z2.BM4ChartSupport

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

namespace Hull

variable {i j n : Num M} {a b c u v x y z : OrdType hM}
variable {R P : Num M → OrdType hM → Prop}
variable {L : Num M → OrdType hM → Prop}
variable {J : Num M → OrdType hM → OrdType hM → OrdType hM → Prop}

def leaf (n : Num M) := pair (zero M) n
def fork (n i j : Num M) := pair (succ n) (pair i j)

def Step (L : Num M → OrdType hM → Prop)
    (J : Num M → OrdType hM → OrdType hM → OrdType hM → Prop)
    (R : Num M → OrdType hM → Prop) (k : Num M) (t : OrdType hM) :=
  (∃ n, k = leaf n ∧ L n t) ∨
  (∃ n i j x y, k = fork n i j ∧ R i x ∧ R j y ∧ J n x y t)

theorem Step.mono (e : Step L J R n x) (l : ∀ i y, R i y → P i y) : Step L J P n x := by
  rcases e with h|⟨t,g,k,u,v,rfl,p,q,h⟩
  · exact .inl h
  · exact .inr ⟨_,_,_,_,_,rfl,l _ _ p,l _ _ q,h⟩

theorem stepDef (f : PredNO L) (g : PredNOOO J) (d : PredNO R) : PredNO (Step L J R) := by
  intro B k z l m
  unfold Step leaf fork
  repeat' first | apply f | apply g | apply d | chart_rule

def Forced (L : Num M → OrdType hM → Prop)
    (J : Num M → OrdType hM → OrdType hM → OrdType hM → Prop)
    (t : OrdType hM) (n : Num M) (x : OrdType hM) :=
  ∀ f r g, (∀ i y, Step L J (Written hM f r g) i y → ol y t → Written hM f r g i y) →
    Written hM f r g n x

def Built (L : Num M → OrdType hM → Prop)
    (J : Num M → OrdType hM → OrdType hM → OrdType hM → Prop)
    (n : Num M) (x : OrdType hM) := ∃ t, Forced L J t n x

set_option maxHeartbeats 1200000 in
theorem builtDef (f : PredNO L) (g : PredNOOO J) : PredNO (Built L J) := by
  intro B k z l m
  unfold Built Forced Step leaf fork
  repeat' first | apply f | apply g | apply D.written | chart_rule

theorem Built.ind (h : Built L J n x) (d : PredNO P)
    (s : ∀ i y, Step L J P i y → P i y) : P n x := by
  obtain ⟨t,h⟩ := h
  obtain ⟨f,r,g,e⟩ := d.write t
  apply ((e _ _).mp (h f r g ?_)).1
  exact fun i y b c => (e _ _).mpr ⟨s i y (b.mono fun _ _ m => ((e _ _).mp m).1),c⟩

theorem Forced.mono (h : Forced L J a n x) (l : ol a b) : Forced L J b n x :=
  fun f r g c => h f r g fun i y p q => c i y p (OrdinalTypes.trans hM q l)

theorem init (e : L n x) : Built L J (leaf n) x := by
  obtain ⟨a,l⟩ := larger x
  exact ⟨a,fun _ _ _ c => c _ _ (.inl ⟨_,rfl,e⟩) l⟩

theorem close (u : Built L J i x) (v : Built L J j y) (e : J n x y z) :
    Built L J (fork n i j) z := by
  obtain ⟨s,a⟩ := u
  obtain ⟨t,b⟩ := v
  obtain ⟨r,rs,rt⟩ := joint s t
  obtain ⟨w,wr,wz⟩ := joint r z
  refine ⟨w,fun f q g c => c _ _ (.inr ⟨_,_,_,_,_,rfl,?_,?_,e⟩) wz⟩
  · exact (a.mono (OrdinalTypes.trans hM rs wr)) f q g c
  · exact (b.mono (OrdinalTypes.trans hM rt wr)) f q g c

theorem roll (s : Step L J (Built L J) n z) : Built L J n z := by
  rcases s with ⟨_,rfl,e⟩|⟨_,_,_,_,_,rfl,u,v,e⟩
  · exact init e
  · exact close u v e

theorem Built.out (b : Built L J n z) (f : PredNO L) (g : PredNOOO J) :
    Step L J (Built L J) n z :=
  b.ind (stepDef f g (builtDef f g)) fun _ _ s => s.mono fun _ _ => roll

end Hull

end IHMS2.Internal.Chart
