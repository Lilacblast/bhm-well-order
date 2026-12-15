import IHMS2Z2.BM4ChartCommonCover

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

open OP Machine Inner Mirror
open Inner.Word Inner.Letter
namespace Arithmetic.Board
variable {X : Real M} {K : Tables} {w : Nat} (b : Board (model hM X) K w)
variable {i j k l n m x y z p q : Num M}
variable {f g : OrdType hM → Num M} {U V : OrdType hM → Obj hM X}
variable {P Q R A B : Obj hM X}

variable {h u : Nat} {D E Y Z : Obj hM X}


variable {d : 0 < w}

open Boundary
local notation "Ω" => lex (order hM X)

variable {a : Obj hM X}


/-- Numerical form of the range clause restricted to first returns. -/
def RangeOK (d : 0 < w) (h : Nat) (p : Num M) :=
  ∀ x y, b.O.firstReturn h p x → b.O.revisit h p y → b.O.earlierAt h p y x →
    (∀ z, b.O.earlierAt h p y z → ¬ b.strict d h (b.O.point p z) p) →
    b.strict d h (b.O.point p y) (b.O.point p x)

theorem rangeBound (u : b.ReturnStep d h P Q)
    (r : b.RangeOK d (h+1) (idOf P)) :
    ¬ b.Seen d (h+1) Q (b.value d P) (b.value d Q) := by
  obtain ⟨p,x,e,q,f⟩ := u
  obtain ⟨a,v⟩ := b.projectsChosen f
  intro s
  obtain ⟨y,m,l,k⟩ := b.seenIff.mp s
  obtain ⟨j,t⟩ := (b.branchVisit e f).mp m
  have g : b.strict d (h+1) (b.O.point (idOf P) y) (b.O.point (idOf P) x) := by
    apply r _ _ e j t
    intro z i
    have w' := (b.branchPortion e f m (z:=z)).mp (.inr (.inr i))
    have n := w'.resolve_left (below_ne hM i.1.1).symm
    have o := (b.branchCut d p.1 q.1 v (b.portionSite m n)).le (order hM X)
    have c := (Ω).tr (l z n) ((Ω).tr (cutUp w (h+1) a (Boundary.normal _)) o)
    exact fun d' => ((b.pageLt d p.1 z).mpr d') c
  obtain ⟨i,_,c⟩ := f
  have z := (b.signLaw d (h+1) _ _ _ y c ((b.sameSupport _ _ _ _ _ c).mpr m.2.1))
  rw [b.id_focus,show b.O.point (b.O.point (idOf P) x) y = b.O.point (idOf P) y by
    rw [Ops.point,Ops.point,b.fstJoin]; rfl] at z
  exact ((b.pageLt d q.1 y).mpr (z.mp g)) k

theorem facts (l : h+1 ≤ w) (C : Obj hM X → Prop) (c : Query C)
    (g : ∀ P, C P → (b.registry d).Level h P)
    (cl : ∀ {P Q}, C P → b.ReturnStep d h P Q → C Q)
    (r : ∀ P, C P → b.RangeOK d (h+1) (idOf P)) :
    (b.observe d h).Facts C where
  defn := c
  closed := cl
  decr := fun _ t => (b.returnShorter t).1
  ne := fun _ t => b.returnApart t
  cap := fun p t => b.capped (g _ p).1 t
  finite := fun P _ => b.finiteSamples d _ P
  bounded := b.smallObservations d h C (fun P a => (g P a).1)
  links := fun _ u _ _ => b.links u
  range := fun t u _ => b.rangeBound u (r _ t)
  covers := b.covers l C g

end Arithmetic.Board
#print axioms Arithmetic.Board.rangeBound
#print axioms Arithmetic.Board.facts

end IHMS2.Internal.Chart
