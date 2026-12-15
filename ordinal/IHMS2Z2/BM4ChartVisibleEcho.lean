import IHMS2Z2.BM4ChartStarErasure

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

variable {A B C D F G Y Z : Obj hM X}
variable {E H : Obj hM X → Obj hM X → Prop}

namespace Boundary
open scoped Classical
open Word

variable {S : Scale hM X} {e : Obj hM X}
variable {hit test : Num M → Obj hM X → Prop} {k l : Num M}

open Letter
variable {w h j : Nat} {a b P Q : Obj hM X}

theorem echoClip (e : Obj hM X) (d : Invariant hit) (f : Invariant test)
    (t : len A = len B) (r : ∀ i, Visible hit A i →
      (hit i (item A i) ↔ test i (item B i)) ∧
      (¬hit i (item A i) → item A i = item B i)) :
    Same (clip e hit A) (clip e test B) := by
  intro i
  rw [live _ d,live _ f,atPos _ d,atPos _ f]
  constructor
  · constructor
    · intro v
      exact ⟨t ▸ v.1,fun j l u => v.2 j l ((r _ (v.down l)).1.mpr u)⟩
    intro v
    have l : below i (len A) := t.symm ▸ v.1
    refine ⟨l,?_⟩
    have a : Closed hM X (fun j => below j i ∧ hit j (item A j)) := by
      unfold Closed
      repeat' first | apply d | apply itemDef | code_rule
    intro j p b
    obtain ⟨k,⟨m,g⟩,u⟩ := a.ambient.min hM ⟨j,p,b⟩
    have q : Visible hit A k :=
      ⟨below_trans hM m l,fun y z h => u y z ⟨below_trans hM z m,h⟩⟩
    exact v.2 _ m ((r _ q).1.mp g)
  intro v
  unfold output
  by_cases p : hit i (item A i)
  · rw [if_pos p,if_pos ((r i v).1.mp p)]
  rw [if_neg p,if_neg (mt (r i v).1.mpr p),(r i v).2 p]

theorem echoNote (w h : Nat) (a : Obj hM X) (t : len A = len B)
    (r : ∀ i, Visible (Hit 0 0 (stop hM X)) (wash A) i →
      (Hit 0 0 (stop hM X) i (item (wash A) i) ↔ Hit w h a i (item (wash B) i)) ∧
      (¬Hit 0 0 (stop hM X) i (item (wash A) i) → item (wash A) i = item (wash B) i)) :
    Same (cut w h a (note B)) (note A) :=
  (cutsShort w h a (wash B)).trans
    (echoClip _ (hitTest 0 0 (stop hM X)) (hitTest w h a) (by rw [washLen,washLen,t]) r).symm

end Boundary
end Inner
#print axioms Inner.Boundary.echoClip
#print axioms Inner.Boundary.echoNote

end IHMS2.Internal.Chart
