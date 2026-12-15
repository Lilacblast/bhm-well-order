import IHMS2Z2.BM4ChartLabels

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

variable {A B C : Obj hM X → Prop}
variable {E H : Obj hM X → Obj hM X → Prop}
variable {F Y Z : Obj hM X}


namespace View
variable {O : View hM X} {K : Coloring hM X}
variable {exit : Obj hM X → Obj hM X → Prop}

structure High (O : View hM X) (K : Coloring hM X) (A paid : Obj hM X → Prop)
    (exit E : Obj hM X → Obj hM X → Prop) (dest : Obj hM X → Prop) : Prop where
  defn : Query A
  drops : K.Drops O.V A
  facts : ∀ k, O.Facts (K.Slice A k)
  exits : ∀ k x z, K.Slice A k x → exit x z →
    O.step x z ∨ K.Lower A k z ∨ paid z
  promote : ∀ k F, Local (K.Slice A k) F → Well O.V (Images exit F) →
    ∃ G, Local dest G ∧ ∀ i j, E (row G i) (row G j) → O.V (row F i) (row F j)

theorem High.recover (h : O.High K A B exit E C)
    (outside : Well O.V B) (above : Well E C) : Well O.V A := by
  apply K.byLabel O.vDef h.defn h.drops
  intro k ih
  apply (h.facts k).localRecovery
  intro F m same b
  have l : Query (K.Lower A k) := by
    intro _ _
    apply K.lowerDef h.defn <;> code_solve
  have p : Query (Images O.step F) := by
    intro _ _
    apply imagesDef O.stepDef <;> code_solve
  have w : Well O.V (Images exit F) := by
    apply (same.union (ih.union outside l) p).mono
    rintro z ⟨i,e⟩
    exact (h.exits k _ _ (m i) e).imp_left (fun g => ⟨i,g⟩)
  obtain ⟨G,t,r⟩ := h.promote k F m w
  exact above G t (fun i j g a => b i j g (r i j a))

end View

structure Layer (hM : Theory.Models M Z2) (X : Real M) where
  obs : View hM X
  colors : Coloring hM X
  domain : Obj hM X → Prop
  actual : Obj hM X → Prop
  inside : ∀ {x}, actual x → domain x
  actDef : Query actual
  drops : colors.Drops obs.V actual
  child : Obj hM X → Obj hM X → Prop
  childDef : Binary child
  exit : Obj hM X → Obj hM X → Prop

namespace Layer
variable (D J : Layer hM X)
open View (Local)

def Recover := ∀ F, Local D.domain F →
  Well D.obs.V (Images D.child F) → ¬Seq.Thin D.obs.V F

def Sound := Well D.obs.V D.actual

structure Up : Prop where
  domain : ∀ x, J.domain x → D.domain x
  order : ∀ x y, J.domain x → J.domain y → D.obs.V x y → J.obs.V x y
  branches : ∀ F, Local J.domain F →
    ∃ H M, D.obs.High D.colors H (fun _ => False) D.exit J.obs.V (Images J.child F) ∧
      Well D.obs.V M ∧ (∀ x, Images D.child F x → H x ∨ M x)

theorem up (t : D.Up J) (r : D.Recover) : J.Recover := by
  intro F m w
  obtain ⟨H,M,h,s,c⟩ := t.branches F m
  have good := h.recover (Well.empty _) w
  intro b
  exact r F (fun i => t.domain _ (m i)) ((good.union s h.defn).mono c)
    (fun i j l v => b _ _ l (t.order _ _ (m i) (m j) v))

structure Down : Prop where
  facts : ∀ k, D.obs.Facts (D.colors.Slice D.actual k)
  branches : ∀ k F, Local (D.colors.Slice D.actual k) F →
    ∃ H, D.obs.High D.colors H
      (fun x => Images D.obs.step F x ∨ D.colors.Lower D.actual k x)
      D.exit J.obs.V J.actual ∧
      (∀ x, Images D.child F x → H x ∨ Images D.obs.step F x ∨ D.colors.Lower D.actual k x)

theorem down (t : D.Down J) (r : D.Recover) (s : J.Sound) : D.Sound := by
  apply D.colors.byLabel D.obs.vDef D.actDef D.drops
  intro k ih
  apply (t.facts k).localRecovery
  intro F m w
  obtain ⟨H,h,c⟩ := t.branches k F m
  have p : Query (Images D.obs.step F) := by
    intro _ _
    apply imagesDef D.obs.stepDef <;> code_solve
  have paid := w.union ih p
  have high := h.recover paid s
  exact r F (fun i => D.inside (m i).1) ((high.union paid h.defn).mono c)

end Layer
end Inner
#print axioms Inner.View.High.recover
#print axioms Inner.Layer.up
#print axioms Inner.Layer.down

end IHMS2.Internal.Chart
