import IHMS2Z2.BM4ChartCheap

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

namespace Limits
variable (D : Limits hM X)
variable {good : SetOf hM X → Prop}

def Prefix (R S : SetOf hM X) (n : Num M) :=
  ∀ i, below i (succ n) → row R i = row S i

def Limit (good : SetOf hM X → Prop) :=
  ∀ L, (∀ n, ∃ R, good R ∧ D.Across R L ∧ Prefix R L n) →
    (∀ n, ∃ k, below n k ∧ D.opened (row L k)) → good L

theorem above (hM : Theory.Models M Z2) (i j : Num M) : ∃ k, below i k ∧ below j k := by
  rcases below_trichotomy hM i j with l|rfl|l
  · exact ⟨_,below_trans hM l (self_succ hM j),self_succ hM j⟩
  · exact ⟨_,self_succ hM i,self_succ hM i⟩
  · exact ⟨_,self_succ hM i,below_trans hM l (self_succ hM i)⟩

variable {D} {F L : SetOf hM X}

theorem Walk.across (e : D.Walk good F)
    (w : ∀ n, row L n = row (row F (succ n)) n) (n : Num M) : D.Across (row F n) L := by
  intro i
  obtain ⟨k,a,b⟩ := above hM n i
  rw [w,←e.fixed b]
  exact (e.later _ _ a).1 i

theorem Walk.strict (e : D.Walk good F)
    (w : ∀ n, row L n = row (row F (succ n)) n) (n : Num M) : D.Improves (row F n) L := by
  refine ⟨e.across w n,?_⟩
  have c : Closed hM X (fun k => row (row F n) k ≠ row L k) := by
    unfold Closed Ne
    inner_solve
  have change : ∃ k, row (row F n) k ≠ row L k := by
    obtain ⟨k,_,s,_⟩ := (e n).2.2.1.2
    refine ⟨k,fun l => ?_⟩
    have p := e.across w (succ n) k
    rw [←l] at p
    exact D.strict ((e n).2.2.1.1 k) p (Ne.symm s) rfl
  obtain ⟨k,b,m⟩ := c.ambient.min hM change
  refine ⟨k,fun i l => Classical.byContradiction (m _ l),b,?_⟩
  obtain ⟨j,u,v⟩ := above hM n k
  obtain ⟨i,p,q,o⟩ := (e.later _ _ u).2
  rcases below_trichotomy hM i k with r|rfl|r
  · apply (m _ r).elim
    rw [w,←e.fixed (below_trans hM r v)]
    exact q
  · rw [w,←e.fixed v]
    exact o
  · apply b.elim
    rw [w,←e.fixed v]
    exact p _ r

theorem Walk.diagonal (e : D.Walk good F)
    (w : ∀ n, row L n = row (row F (succ n)) n) :
    (∀ n, ∃ R, good R ∧ D.Across R L ∧ Prefix R L n) ∧
    (∀ n, ∃ k, below n k ∧ D.opened (row L k)) ∧
    ∀ U, good U → ¬D.Improves L U := by
  have a (n) : Prefix (row F (succ n)) L n := fun i h => (e.fixed h).trans (w i).symm
  refine ⟨fun n => ⟨_,(e _).1,e.across w _,a n⟩,?_,?_⟩
  · intro n
    obtain ⟨k,_,ne,r⟩ := (e.strict w (succ n)).2
    refine ⟨k,?_,r⟩
    rcases below_trichotomy hM n k with s|rfl|s
    · exact s
    · exact (ne (a _ _ (self_succ hM _))).elim
    · exact (ne (a _ _ ((below_succ hM _ _).mpr (.inl s)))).elim
  · intro U r b
    obtain ⟨k,_,ne,_⟩ := b.2
    have v := D.drop (b.1 k) ne
    rw [w] at v
    exact (e k).2.2.2 _ r (D.chain (e.strict w _) b) v

theorem noRows (d : Query good) (init : ∃ R, good R)
    (grow : ∀ R, good R → ∃ S, good S ∧ D.Improves R S) (limit : D.Limit good) :
    False := by
  obtain ⟨F,h⟩ := D.walk d init grow
  obtain ⟨L,w⟩ := diagExists F
  obtain ⟨a,b,c⟩ := Walk.diagonal (D := D) (good := good) (F := F) h w
  obtain ⟨U,e,i⟩ := grow L (limit _ a b)
  exact c U e i

end Limits
end Inner
#print axioms Inner.Limits.Walk.diagonal
#print axioms Inner.Limits.noRows

end IHMS2.Internal.Chart
