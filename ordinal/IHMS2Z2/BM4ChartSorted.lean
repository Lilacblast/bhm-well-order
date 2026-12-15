import IHMS2Z2.BM4ChartWords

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

namespace Word
variable {A B C F Y Z : Obj hM X}
variable {E : Obj hM X → Obj hM X → Prop}

theorem indexedPair {P : Obj hM X → Prop} (w : Well E P)
    (m : ∀ i, P (right (row F i))) : ¬Seq.Thin (Pair E) F := by
  let q := fun i j => below (read (left (row F i))) (succ (read (left (row F j))))
  have d : Seq.Test hM X q := by
    intro _ _ _ _
    unfold q
    repeat' pair_rule
  have l : Seq.Robust hM X q := by
    intro A _
    exact numGood (hM := hM) (X := X) (p := fun i => read (left (row F (get A i))))
      (by repeat' pair_rule)
  obtain ⟨i,j,a,b,c⟩ := Seq.product d l
    (w.robust (p := fun i => right (row F i)) (by repeat' pair_rule) m)
  exact fun g => g i j a ⟨b,c⟩

theorem words {P : Obj hM X → Prop} (e : Binary E)
    (tr : ∀ {x y z}, E x y → E y z → E x z) (s : ∀ i, Sorted E (row F i))
    (w : Well E P) (m : ∀ i x, In (row F i) x → P x) :
    ¬Seq.Thin (Weak E) F := by
  have d : Invariant (fun i => Indexed (row F i)) := by
    intro _ _ _ _
    apply indexedDef <;> code_solve
  have t := Seq.noBadDom (pairDef e) d (fun i => bounded _) (by
    intro G g
    apply indexedPair w
    intro j
    obtain ⟨i,k,l,b⟩ := g j
    rw [←b,right_couple]
    exact m i _ ⟨k,l,rfl⟩)
  exact fun bad => t (fun i j l u => bad i j l (weakOfDom tr (s j) u))

end Word

namespace Layer
variable (D : Layer hM X)

structure BottomFor (K : Coloring hM X) : Prop where
  drops : K.Drops D.obs.V D.domain
  sorted : ∀ F, View.Local D.domain F →
    ∃ G : Obj hM X, (∀ i, Word.Sorted D.obs.V (row G i)) ∧
      (∀ i y, Word.In (row G i) y → D.child (row F i) y) ∧
      ∀ i j, K.tag (row F i) = K.tag (row F j) →
        Word.Weak D.obs.V (row G i) (row G j) → D.obs.V (row F i) (row F j)

def Bottom := ∃ K, D.BottomFor K

theorem bottom (b : D.Bottom) : D.Recover := by
  obtain ⟨K,b⟩ := b
  intro F m w
  let family := fun x => ∃ i, row F i = x
  have sub (x) (e : family x) : D.domain x := by
    obtain ⟨i,rfl⟩ := e
    exact m _
  have d : K.Drops D.obs.V family :=
    fun _ _ a t => b.drops _ _ (sub _ a) (sub _ t)
  have good : Well D.obs.V family := by
    apply K.merge d
    intro k Y g bad
    obtain ⟨G,s,t,r⟩ := b.sorted Y (fun i => sub _ (g i).1)
    apply Word.words (F := G) D.obs.vDef D.obs.vt s w
    · intro i y p
      obtain ⟨j,h⟩ := (g i).1
      exact ⟨j,by rw [h];exact t i y p⟩
    · intro i j l p
      exact bad i j l (r i j ((g i).2.trans (g j).2.symm) p)
  exact good F (fun i => ⟨i,rfl⟩)

end Layer
end Inner
#print axioms Inner.Word.words
#print axioms Inner.Layer.bottom

end IHMS2.Internal.Chart
