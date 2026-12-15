import IHMS2Z2.BM4ChartStampBooks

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

namespace Stamp

variable {I : Obj hM X → Obj hM X → Prop} {K : Coloring hM X}
variable {P Q : Obj hM X → Prop}

/-- Bare marked roots in a single root class read the same book. -/
theorem markPool {erase : Obj hM X → Obj hM X} (d : Action erase)
    (h : K.Drops E P)
    (paid : ∀ x, P x → ∃ s, ∀ y, P y → K.tag y = K.tag x → Book E I s (erase y))
    (reflect : ∀ x y, P x → P y → K.tag x = K.tag y → E (erase x) (erase y) → E x y) :
    Well E P := by
  apply K.merge h
  intro k F m b
  obtain ⟨s,t⟩ := paid _ (m (zero M)).1
  obtain ⟨G,w⟩ := tabulate (f := fun i => erase (row F i)) (by apply d;code_solve)
  have l (i j) := (m i).2.trans (m j).2.symm
  apply bookWell (E := E) (H := I) s G (fun i => by rw [w];exact t _ (m i).1 (l i _))
  intro i j a
  rw [w,w]
  exact fun e => b i j a (reflect _ _ (m i).1 (m j).1 (l i j) e)

structure Raise (K : Coloring hM X) (E I H : Obj hM X → Obj hM X → Prop)
    (P Q : Obj hM X → Prop) where
  base : Obj hM X → Obj hM X
  baseDef : Action base
  rank : ∀ x, P x → Rank (base x)
  lift : Obj hM X → Obj hM X → Obj hM X → Obj hM X
  liftDef : ∀ s b, Action (fun x => lift x s b)
  send : ∀ x s b, P x → Valid s → Rank b → Before (base x) (left s) →
    Before (left s) b → Pays E I x s → Q (lift x s b)
  reflect : ∀ x y s b, P x → P y → Valid s → Rank b →
    Before (base x) (left s) → Before (base y) (left s) → Before (left s) b →
    K.tag x = K.tag y → H (lift x s b) (lift y s b) → E x y

theorem Raise.promote (d : Raise K E I H P Q) (k F : Obj hM X)
    (m : View.Local (K.Slice P k) F) (w : Well E (Images I F)) :
    ∃ G, View.Local Q G ∧ ∀ i j, H (row G i) (row G j) → E (row F i) (row F j) := by
  obtain ⟨s,b,r,t,l,_,v⟩ := collective d.baseDef (fun i => d.rank _ (m i).1) w
  obtain ⟨G,g⟩ := tabulate (f := fun i => d.lift (row F i) s b)
    (by apply d.liftDef;code_solve)
  refine ⟨G,?_,?_⟩
  · intro i
    rw [g]
    exact d.send _ _ _ (m i).1 r t (v i).1 l (v i).2
  intro i j
  rw [g,g]
  exact d.reflect _ _ _ _ (m i).1 (m j).1 r t (v i).1 (v j).1 l
    ((m i).2.trans (m j).2.symm)

end Stamp
end Inner
#print axioms Inner.Stamp.markPool
#print axioms Inner.Stamp.Raise.promote

end IHMS2.Internal.Chart
