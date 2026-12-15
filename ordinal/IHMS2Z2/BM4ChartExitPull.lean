import IHMS2Z2.BM4ChartExitTransport
import IHMS2Z2.BM4ChartProjectComposition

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


theorem bareFocus (h : Nat) (P : Obj hM X) (x) : ∃ q, b.O.bare h (b.O.point (idOf P) x) q :=
  b.eraseExists h _

theorem undoBare (m : h ≤ w) (l : u ≤ h) (p : b.Bare h P Q)
    (v : below (b.O.root (idOf P)) x) (r : b.Bare u (b.focus P x) A)
    (s : b.Bare u (b.focus Q x) B) (g : b.Projects u B R) :
    b.Projects u A R := by
  obtain ⟨a,y,z⟩ := g
  have r₁ := r.2
  have s₁ := s.2
  rw [id_focus] at r₁ s₁
  rw [s.1,tape_focus,p.1] at y
  exact ⟨a,by rw [r.1,tape_focus]; exact y,
    b.closed _ ⟨h,m,.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (⟨u,l,.inl ⟨_,_,_,a,x,_,_,p.2,v,r₁,s₁,z,rfl⟩⟩))))))))⟩⟩

theorem undoLift (m : h ≤ w) (l : u ≤ h) (t : b.Geom h P) (d : b.Prepared h P)
    (p : b.O.lift h (idOf P) (idOf Q)) (e : Tape.Prefix (tape P) (tape Q))
    (v : below (b.O.root (idOf P)) x) (f : ¬ b.O.rises (idOf P) u (b.O.root (idOf P)) x)
    (r : b.Bare u (b.focus P x) A) (s : b.Bare u (b.focus Q x) B) (g : b.Projects u B R) :
    b.Projects u A R := by
  obtain ⟨a,y,z⟩ := g
  have r₁ := r.2
  have s₁ := s.2
  rw [id_focus] at r₁ s₁
  rw [s.1,tape_focus] at y
  exact ⟨a,by rw [r.1,tape_focus]; exact y.earlier e,
    b.closed _ ⟨h,m,.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (⟨u,l,.inr ⟨_,_,_,a,x,_,_,t.2,d.2,p,l,v,f,r₁,s₁,z,rfl⟩⟩))))))))⟩⟩

end Arithmetic.Board
#print axioms Arithmetic.Board.undoBare
#print axioms Arithmetic.Board.undoLift

end IHMS2.Internal.Chart
