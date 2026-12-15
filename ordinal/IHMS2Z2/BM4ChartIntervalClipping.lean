import IHMS2Z2.BM4ChartWordBoundary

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

theorem Band.up (b : Band S e hit) (k : Num M) (A : Obj hM X) :
    S.le A (output e hit k A) := by
  unfold output
  split
  · exact b.last _ _ ‹_›
  exact S.refl _

theorem Band.mono (b : Band S e hit) (k : Num M) (p : S.le A B) :
    S.le (output e hit k A) (output e hit k B) := by
  rw [output]
  split
  · rename_i a
    rw [output]
    split
    · exact S.refl _
    rename_i v
    exact (S.total e B).resolve_right fun t => v (b.rise _ _ _ a p t)
  exact S.tr p (b.up k _)

theorem Band.wasHit (b : Band S e hit) (k : Num M) (A : Obj hM X) :
    hit k (output e hit k A) ↔ hit k A := by
  unfold output
  split
  · exact iff_of_true (b.endpt k) ‹_›
  exact Iff.rfl

theorem Band.unchanged (b : Band S e hit) (d : Invariant hit)
    (u : Visible hit A k)
    (r : (columns S).EqualUntil (clip e hit A) (clip e hit B) k) :
    Clear hit B k ∧ (columns S).EqualUntil A B k := by
  have previous (i) (v : below i k) :
      below i (len B) ∧ ¬hit i (item B i) ∧ S.Tie (item A i) (item B i) := by
    have a := (live e d A i).mpr (u.down v)
    have l : Pad S i (clip e hit A) (clip e hit B) ∧
        Pad S i (clip e hit B) (clip e hit A) := r _ v
    obtain ⟨f,g⟩ := l.1 a
    have h := (l.2 f).2
    rw [atPos e d,atPos e d] at g h
    have p : output e hit i (item A i) = item A i := if_neg (u.2 i v)
    rw [p] at g h
    have q : ¬hit i (item B i) := by
      intro j
      rw [output,if_pos j] at g h
      exact u.2 _ v (b.rise _ _ _ (b.endpt i) h g)
    have t : output e hit i (item B i) = item B i := if_neg q
    rw [t] at g h
    exact ⟨((live e d _ _).mp f).1,q,g,h⟩
  refine ⟨fun i v => (previous i v).2.1,?_⟩
  intro i v
  obtain ⟨l,_,g,h⟩ := previous i v
  exact ⟨fun _ => ⟨l,g⟩,fun _ => ⟨(u.down v).1,h⟩⟩

theorem Band.monotone (b : Band S e hit) (d : Invariant hit) (t : (lex S).le A B) :
    (lex S).le (clip e hit A) (clip e hit B) := by
  apply Classical.byContradiction
  intro r
  obtain ⟨k,l,p⟩ := (strict S _ _).mp r
  apply p
  intro j
  have u := (live e d A k).mp j
  obtain ⟨f,g⟩ := b.unchanged (B := B) d u (fun i v => ⟨(l i v).2,(l i v).1⟩)
  obtain ⟨q,r⟩ := t k (fun i v => (g i v).2) u.1
  refine ⟨(live e d B k).mpr ⟨q,f⟩,?_⟩
  rw [atPos e d,atPos e d]
  exact b.mono k r

/-- After reaching a cell equivalent to the terminal symbol there can
    be no later item. Equality of the underlying set codes is not needed. -/
def Terminal (S : Scale hM X) (e A : Obj hM X) :=
  ∀ k, below k (len A) → ∀ i, below i k → ¬ S.Tie (item A i) e

theorem Band.terminal (b : Band S e hit) (d : Invariant hit) (A : Obj hM X) :
    Terminal S e (clip e hit A) := by
  intro k t i v r
  have a := ((live e d _ _).mp t).2 _ v
  rw [atPos e d,output,if_neg a] at r
  exact a (b.rise _ _ _ (b.endpt i) r.2 r.1)

theorem Band.extensive (b : Band S e hit) (d : Invariant hit) (t : Terminal S e A) :
    (lex S).le A (clip e hit A) := by
  intro k prev valid
  have u : Clear hit A k := by
    intro i p f
    have r : Closed hM X (fun j => hit j (item A j)) := by
      unfold Closed
      apply d <;> repeat' first | apply itemDef | code_rule
    obtain ⟨j,a,v⟩ := r.ambient.min hM ⟨i,f⟩
    have l : below j k := by
      rcases below_trichotomy hM i j with z|z|z
      · exact (v _ z f).elim
      · rwa [←z]
      exact below_trans hM z p
    have h := (prev j l ((live e d _ _).mpr ⟨below_trans hM l valid,v⟩)).2
    rw [atPos e d,output,if_pos a] at h
    exact t _ valid _ l ⟨b.last _ _ a,h⟩
  refine ⟨(live e d A k).mpr ⟨valid,u⟩,?_⟩
  rw [atPos e d]
  exact b.up k _

end Boundary
end Inner
#print axioms Inner.Boundary.Band.monotone
#print axioms Inner.Boundary.Band.extensive

end IHMS2.Internal.Chart
