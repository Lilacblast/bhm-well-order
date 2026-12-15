import IHMS2Z2.BM4ChartThresholdReadings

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


theorem chosenProj (r : b.Chosen h P Q a) : b.Projects h P Q := by
  obtain ⟨i,e,t,_⟩ := r
  exact ⟨i,e,t⟩

theorem seenFrom (g : b.Geom h P) (q : b.Geom h Q) (e : b.Entry h P x)
    (v : b.Chosen h (b.focus P x) Q a) (t : (Ω).le A (b.value d P))
    (s : b.Through d h a Q A B) : b.Seen d h P A B := by
  apply b.seenIff.mpr
  have l : (Ω).le A (b.atCol d h P (b.O.root (idOf P))) := by
    rw [atCol,b.focusPage]
    exact (Ω).tr t ((b.pageRoot d g).symm.le _)
  have f := b.chosenProj v
  rcases s with ⟨u,r⟩|⟨m,⟨y,k,z⟩,u,r⟩
  · have j := (b.windowRoot d (b.useAt (b.usable g) x) q v).le (order hM X)
    refine ⟨x,e.1,?_,(Ω).tr r j⟩
    intro i p
    rcases (b.firstPortion e).mp p with rfl|rfl
    · exact l
    exact (Ω).tr u j
  rw [z.1.2.2] at r
  refine ⟨y,((b.branchVisit e f).mp k).1,?_,
    (Ω).tr r ((b.branchCut d g q v k.2.1).le _)⟩
  intro i p
  rcases (b.branchPortion e f k).mp p with rfl|w'
  · exact l
  exact (Ω).tr u ((Ω).tr (cutMono _ _ _ (z.1.2.1 i w'))
    ((b.branchCut d g q v (b.portionSite k w')).le _))

theorem throughFrom (g : b.Geom h P) (q : b.Geom h Q) (e : b.Entry h P x)
    (v : b.Chosen h (b.focus P x) Q a) (p : b.Visit h P y)
    (c : y = x ∨ b.Prior h P y x) (s : b.Along d h P y A B) :
    b.Through d h a Q A B := by
  rcases c with rfl|t
  · have j := (b.windowRoot d (b.useAt (b.usable g) y) q v).symm.le (order hM X)
    exact .inl ⟨(Ω).tr (s.1 y (.inr (.inl rfl))) j,(Ω).tr s.2 j⟩
  have f := b.chosenProj v
  have k := (b.branchVisit e f).mpr ⟨p,t⟩
  obtain ⟨m,z⟩ := b.sampleExists d k
  obtain ⟨i,l,r⟩ := z.1.1
  refine .inr ⟨m,⟨y,k,z⟩,?_,?_⟩
  · rw [←r]
    exact (Ω).tr (s.1 i ((b.branchPortion e f k).mpr (.inr l)))
      ((b.branchCut d g q v (b.portionSite k l)).symm.le _)
  rw [z.1.2.2]
  exact (Ω).tr s.2 ((b.branchCut d g q v k.2.1).symm.le _)

theorem links (u : b.ReturnStep d h P Q) (t : (Ω).le A (b.value d P))
    (c : (Ω).le A (b.value d Q) ∧ (Ω).le B (b.value d Q) ∨ b.Seen d (h+1) Q A B) :
    b.Seen d (h+1) P A B := by
  obtain ⟨g,x,e,q,v⟩ := u
  obtain ⟨a,r⟩ := b.projectsChosen v
  exact b.seenFrom g.1 q.1 e r t (b.passThrough d a q.1 c)

end Arithmetic.Board
#print axioms Arithmetic.Board.seenFrom
#print axioms Arithmetic.Board.throughFrom
#print axioms Arithmetic.Board.links

end IHMS2.Internal.Chart
