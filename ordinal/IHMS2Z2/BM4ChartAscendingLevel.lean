import IHMS2Z2.BM4ChartMarkedClass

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


theorem toPool (l : h+1 ≤ w) (p : b.Available d h P) (e : b.IsExit (h+1) P x)
    (r : b.O.flag (idOf P) (b.O.lit (h+1)) x = succ i)
    (q : (b.registry d).Draw h (b.focus P x) Q) : b.Pool d h Q := by
  have t : b.Projects (h+1) (b.focus P x) Q := q.2
  have z := b.projRoot t
  have v : b.OnSite (h+1) (b.focus P x) x := by
    apply (b.onProjects t _).mpr
    have u := b.geoActive (h+1) _ q.1.1.2
    rw [z] at u
    exact u
  have c := b.cellProjects (Nat.le_refl _) t v
  rw [b.id_focus,b.focusCell] at c
  refine ⟨q.1,i,?_,?_⟩
  · rw [Signed,Ops.flag,z,←c]
    exact r
  intro A a
  have old : below i (Tape.count (tape P)) := by
    rw [← p.1.1.2]
    exact b.readyStock _ _ p.1.2 (b.O.lit (h+1)) x i r
  obtain ⟨n,u,k⟩ := t
  rw [b.tape_focus] at u
  rw [u.1.2 i old]
  refine b.oldBook p.2 e r (b.levelBare l a q.1) ?_
  intro B s
  apply b.bareBoth l _ s a
  exact ⟨n,by rw [b.tape_focus];exact u,k⟩

theorem upperSplit (l : h+1 ≤ w) (g : (b.registry d).Level (h+1) P)
    (u : b.Child d h P Q) :
    (∃ x, b.One (h+1) P x ∧ (b.registry d).Draw h (b.focus P x) Q) ∨ b.Pool d h Q := by
  obtain ⟨x,k,t⟩ := u
  have v := (b.availableLevel g l).2
  have e := b.leaves k
  rcases b.flagCases (b.O.flag (idOf P) (b.O.lit (h+1)) x) with z|⟨i,z⟩
  · exact Or.inl ⟨x,b.ascend _ _ _ v.1.2 k (b.upperRise _ (Nat.zero_lt_succ _) _ _ g.1.2 e z),t⟩
  exact Or.inr (b.toPool l v e z t)

theorem up (d : 0 < w) (l : h+1 < w) : (b.deck d h).Up (b.deck d (h+1)) := by
  have l' := Nat.le_of_lt l
  refine ⟨fun _ v => (b.availableLevel v l').1,fun _ _ _ _ v => v,?_⟩
  intro F t
  have g : Local ((b.registry d).Level (h+1)) F := t
  have v : Local (b.Available d h) F := fun i => (b.availableLevel (g i) l').2
  refine ⟨b.Peak d h F,b.Pool d h,b.peakHigh l v _ (Inner.Images (b.Child d (h+1)) F)
    ?_ ?_ ?_,b.poolWell d l,?_⟩
  · intro _ _
    apply imagesDef (b.childDef d _) <;> code_solve
  · intro i x _ e _
    exact e.2.2 (b.upperRise _ (Nat.zero_lt_succ _) _ _ (g i).1.2 e.1 e.2.1)
  · rintro P A B ⟨i,x,u,j⟩ r s a p
    obtain ⟨q,k,e⟩ := b.sendLevel l' (g i) u.1 j s a r p
    exact ⟨_,⟨by rw [idOf_site];exact k,tape_site ..⟩,i,x,b.unitKid _ _ _ u,e⟩
  rintro P ⟨i,u⟩
  exact (b.upperSplit l' (g i) u).imp_left fun ⟨x,q⟩ => ⟨i,x,q⟩

end Arithmetic.Board
#print axioms Arithmetic.Board.toPool
#print axioms Arithmetic.Board.upperSplit
#print axioms Arithmetic.Board.up

end IHMS2.Internal.Chart
