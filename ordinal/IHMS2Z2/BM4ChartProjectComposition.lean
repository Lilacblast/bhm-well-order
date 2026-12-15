import IHMS2Z2.BM4ChartRepointing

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


theorem readyAt (t : b.Prepared h P) (l : h ≤ w) (m : b.OnSite (h+1) P x) :
    b.Prepared h (b.focus P x) := by
  refine ⟨b.atTape t.1 _,?_⟩
  rw [id_focus]
  exact b.closed _ ⟨h,l,.inr (.inr (.inl (.inl ⟨_,_,t.2,m,rfl⟩)))⟩

theorem readyPass (t : b.Prepared h P) (l : h ≤ w) (g : b.Geom h Q)
    (u : b.Projects h P Q) : b.Prepared h Q := by
  obtain ⟨a,_,r⟩ := u
  exact ⟨g.1,b.closed _ ⟨h,l,.inr (.inr (.inl (.inr ⟨_,_,a,t.2,g.2,r,rfl⟩)))⟩⟩

theorem across (l : h ≤ w) (p : b.Projects h P Q)
    (m : b.OnSite h P x) (u : b.Projects h (b.focus Q x) R) :
    b.Projects h (b.focus P x) R := by
  obtain ⟨a,t,r⟩ := p
  obtain ⟨c,v,s⟩ := u
  rw [id_focus] at s
  rw [tape_focus] at v
  refine ⟨a,?_,?_⟩
  · rw [tape_focus]
    exact t.later v.1
  rw [id_focus]
  exact b.closed _ ⟨h,l,.inr (.inr (.inr (.inr (.inl (⟨_,_,_,a,c,x,r,m,s,rfl⟩)))))⟩

theorem upward (l : h ≤ w) (t : b.Prepared h P) (p : b.Projects h P Q)
    (u : b.Projects (h+1) Q R) : b.Projects (h+1) P R := by
  obtain ⟨a,y,r⟩ := p
  obtain ⟨c,v,s⟩ := u
  exact ⟨a,y.later v.1,b.closed _ ⟨h,l,.inr (.inr (.inr (.inr (.inr (.inl (⟨_,_,_,a,c,t.2,r,s,rfl⟩))))))⟩⟩

def Bare (h : Nat) (P Q : Obj hM X) :=
  tape Q = tape P ∧ b.O.bare h (idOf P) (idOf Q)

theorem bareBoth (l : h ≤ w) (p : b.Projects h P Q)
    (t : b.Bare h P A) (u : b.Bare h Q B) :
    b.Projects h A B := by
  obtain ⟨a,y,r⟩ := p
  exact ⟨a,by rw [t.1,u.1];exact y,b.closed _ ⟨h,l,.inr (.inr (.inr (.inr (.inr (.inr (.inl (⟨_,_,a,_,_,r,t.2,u.2,rfl⟩)))))))⟩⟩

theorem through (l : h ≤ w) (p : b.Projects h P Q)
    (m : b.OnSite h P x) (t : b.Bare h (b.focus P x) A)
    (u : b.Bare h (b.focus Q x) B) (v : b.Projects h B R) :
    b.Projects h A R := by
  obtain ⟨a,y,r⟩ := p
  obtain ⟨c,z,s⟩ := v
  rw [u.1,tape_focus] at z
  have v₁ := t.2
  have v₂ := u.2
  rw [id_focus] at v₁ v₂
  exact ⟨a,by rw [t.1,tape_focus];exact y.later z.1,
    b.closed _ ⟨h,l,.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (⟨_,_,_,a,c,x,_,_,r,m,v₁,v₂,s,rfl⟩))))))))⟩⟩

end Arithmetic.Board
#print axioms Arithmetic.Board.across
#print axioms Arithmetic.Board.upward
#print axioms Arithmetic.Board.bareBoth
#print axioms Arithmetic.Board.through

end IHMS2.Internal.Chart
