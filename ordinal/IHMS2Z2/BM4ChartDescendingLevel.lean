import IHMS2Z2.BM4ChartPeakRecovery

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


open Inner.View (Local)
variable {F G : Obj hM X}


theorem onOne (g : b.Geom h P) (s : b.One h P x) : b.OnSite h P x :=
  ⟨(b.geoActive _ _ g.2).1,s.1.2.1.1,s.1.2.2⟩

theorem leaves (e : b.Kid h P x) : b.IsExit h P x :=
  ⟨e.2.1,e.1.2.2,e.1.2.1,fun y v l u => (e.2.2 y v l u).elim⟩

theorem outside (l : h+1 ≤ w) {k : Obj hM X}
    (a : Local ((b.shade d (h+1)).Slice (b.Actual d h) k) F) (i y)
    (e : b.IsExit (h+1) (row F i) y)
    (t : ¬b.O.rises (idOf (row F i)) (h+1) (b.O.root (idOf (row F i))) y)
    (q : (b.registry d).Draw h (b.focus (row F i) y) Q) :
    Inner.Images (b.ReturnStep d h) F Q ∨ (b.shade d (h+1)).Lower (b.Actual d h) k Q := by
  have u := (a i).1
  rcases b.shallow u.1 (b.actualBase u) (b.actualClass u) e t q with r|r
  · exact Or.inl ⟨i,r⟩
  exact Or.inr ⟨b.actualClosed l u (b.exitOn u.1.1 e) q,(a i).2 ▸ r⟩

theorem down (d : 0 < w) (l : h+1 < w) : (b.deck d h).Down (b.deck d (h+1)) := by
  have l' := Nat.le_of_lt l
  refine ⟨b.actualFacts d l',?_⟩
  intro k F m
  have a : Local ((b.shade d (h+1)).Slice (b.Actual d h) k) F := m
  have v : Local (b.Available d h) F := fun i => b.actualAvailable l (a i).1
  refine ⟨b.Peak d h F,b.peakHigh l v _ _ (b.actualDef d (h+1))
    (fun i y _ e => b.outside l' a i y e.1 e.2.2) ?_,?_⟩
  · rintro P A B ⟨i,x,u,g⟩ r s t p
    have z := (a i).1
    have w := b.actualClosed l' z (b.onOne z.1.1 u) g
    obtain ⟨q,r',j⟩ := b.actualRaise l w s t r p
    exact ⟨_,⟨by rw [idOf_site];exact r',tape_site ..⟩,j⟩
  rintro P ⟨i,x,u,q⟩
  change b.Kid (h+1) (row F i) x at u
  by_cases r : b.O.rises (idOf (row F i)) (h+1) (b.O.root (idOf (row F i))) x
  · exact Or.inl ⟨i,x,b.ascend _ _ _ (v i).1.2 u r,q⟩
  exact Or.inr (b.outside l' a i x (b.leaves u) r q)

end Arithmetic.Board
#print axioms Arithmetic.Board.onOne
#print axioms Arithmetic.Board.outside
#print axioms Arithmetic.Board.down

end IHMS2.Internal.Chart
