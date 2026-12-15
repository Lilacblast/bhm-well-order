import IHMS2Z2.BM4ChartRestoration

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

def Old (a A : Obj hM X) :=
  ∀ i, below i (len A) → kind (item A i) = zero M → Before (left (name (item A i))) a

theorem oldDef : Binary (@Old M hM X) := by
  intro _ _ _ _
  unfold Old kind name
  repeat' first | apply lenDef | apply itemDef | pair_rule

theorem Old.fixed (w h : Nat) (p : Old a A) :
    Same (cut w h a A) (short A) := by
  apply congr _ (hitTest _ _ _) (hitTest _ _ _) (A := A) (B := A) (fun _ => ⟨Iff.rfl,fun _ => rfl⟩)
  intro k v
  exact ⟨fun u => ⟨u.1,fun d => ((u.2 d).2 (p k v d)).elim⟩,
    fun u => ⟨u.1,fun d => False.elim (by simpa [RowBelow] using (u.2 d).1)⟩⟩

theorem fixedOld (w h : Nat) (p : Old a A) : Restores w h a A A :=
  (cutsShort w h a A).trans (p.fixed w h)

theorem Restores.enlarge (p : Restores w j a A B) (l : j ≤ h) (f : Old a A) :
    Restores w h a A B :=
  Restores.comp (fixedOld w h f) p l (.inl rfl)

theorem Restores.raise (p : Restores w h a A B)
    (q : Restores w (h+1) b B C) (u : a = b ∨ Before a b) (f : Old a A) :
    Restores w (h+1) a A C :=
  (p.enlarge (Nat.le_succ _) f).comp q (Nat.le_refl _) u

theorem oldTape (t : Tape.Typed P A) (d : Tape.Good P)
    (r : Tape.bound P = a ∨ Before (Tape.bound P) a) :
    Old a (Tape.printWord P A) := by
  intro i v k
  rw [Tape.size] at v
  rw [Tape.look,render,kind_field] at k
  have q := t i v
  rw [Fits,if_pos k] at q
  rw [Tape.look,render,name_field,renderName,if_pos k]
  have l := d.2.1 _ q
  exact r.elim (fun e => e ▸ l) l.trans

theorem oldCut (t : Tape.Typed P A) (d : Tape.Extends P Q n) (g : Tape.Good Q) :
    Old (Tape.key Q n) (Tape.printWord P A) := by
  intro i v k
  rw [Tape.size] at v
  rw [Tape.look,render,kind_field] at k
  have q := t i v
  rw [Fits,if_pos k] at q
  rw [Tape.look,render,name_field,renderName,if_pos k,←d.1.2 _ q]
  apply (d.cut g _ (d.1.within q)).mpr
  rcases (below_succ hM _ _).mp d.2.1 with l|l
  · exact below_trans hM q l
  rwa [←l]

end Boundary
end Inner
#print axioms Inner.Boundary.Restores.raise
#print axioms Inner.Boundary.oldCut

end IHMS2.Internal.Chart
