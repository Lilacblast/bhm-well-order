import IHMS2Z2.BM4ChartSequences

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

def Lists (U V : SetOf hM X) := ∀ W, Before W U → ∃ i, row V i = W
def Rank (U : SetOf hM X) := ∃ V, Lists U V

theorem SetExpr.lists (a : SetExpr X U) (b : SetExpr X V) :
    Form X (fun v => Lists (U v) (V v)) := by
  unfold Lists
  apply Form.allS
  have c : SetExpr X (fun v => U (fst v)) := SetExpr.pull (U := U) a (input X).fst
  have d : SetExpr X (fun v => V (fst (fst v))) := SetExpr.pull (U := V) b (input X).fst.fst
  inner_solve

theorem SetExpr.rank (a : SetExpr X U) : Form X (fun v => Rank (U v)) := by
  unfold Rank
  apply Form.exS
  exact SetExpr.lists (SetExpr.pull (U := U) a (input X).fst) (SetExpr.decoded (input X).snd)

theorem Rank.first (hM : Theory.Models M Z2) (X : Real M) :
    ∃ R : SetOf hM X, Rank R ∧ ∀ S, ¬Before S R := by
  obtain ⟨R,_,h⟩ := Query.min (P := fun _ : SetOf hM X => True)
    (fun _ => Form.truth X) ⟨decode X (bot hM),trivial⟩
  have e (S) (l : Before S R) := (h S trivial).elim l.ne (fun w => Before.irrefl _ (l.trans w))
  exact ⟨R,⟨R,fun S l => (e S l).elim⟩,e⟩

theorem gather (R S : SetOf hM X) : ∃ G,
    (∀ i, row G (pair i (zero M)) = row R i) ∧
    (∀ i j, row G (pair i (succ j)) = row (row S i) j) := by
  let p := fun k l => ∃ i n, k = pair i n ∧
    ((n = zero M ∧ (row R i).has l) ∨ (∃ j, n = succ j ∧ (row (row S i) j).has l))
  have d : Form X (fun v : OrdType hM => p (number (fst v)) (number (snd v))) := by
    unfold p
    inner_solve
  obtain ⟨G,u⟩ := rows d
  refine ⟨G,?_,?_⟩
  · intro i
    apply SetOf.ext
    intro l
    rw [u]
    constructor
    · rintro ⟨m,n,h,w⟩
      obtain ⟨rfl,rfl⟩ := DiagramPairing.injective hM h
      rcases w with ⟨_,e⟩|⟨j,k,_⟩
      · exact e
      · exact ((hM _ .nonzero) _ k.symm).elim
    · exact fun g => ⟨_,_,rfl,.inl ⟨rfl,g⟩⟩
  · intro i j
    apply SetOf.ext
    intro l
    rw [u]
    constructor
    · rintro ⟨m,n,h,w⟩
      obtain ⟨rfl,rfl⟩ := DiagramPairing.injective hM h
      rcases w with ⟨k,_⟩|⟨t,k,e⟩
      · exact ((hM _ .nonzero) _ k).elim
      · have eq : j = t := (hM _ .injective) _ _ k
        rw [eq]
        exact e
    · exact fun g => ⟨_,_,rfl,.inr ⟨j,rfl,g⟩⟩

theorem Rank.beyond (R : SetOf hM X) (a : ∀ i, Rank (row R i)) :
    ∃ T, Rank T ∧ ∀ i, Before (row R i) T := by
  have d : Invariant (fun i V => Lists (row R i) V) := by
    intro f V c b
    apply SetExpr.lists <;> inner_solve
  obtain ⟨S,s⟩ := chooseAll (P := fun i V => Lists (row R i) V) d a
  obtain ⟨G,f,g⟩ := gather R S
  let B := fun U => ¬∃ n, row G n = U
  have q : Query B := by
    apply Query.ofCodes
    unfold B
    inner_solve
  obtain ⟨T,t,v⟩ := Query.min (P := B) q (diagonal G)
  have l : Rank T := by
    refine ⟨G,fun V h => ?_⟩
    apply Classical.byContradiction
    exact fun k => (v _ k).elim h.ne (fun m => Before.irrefl _ (h.trans m))
  refine ⟨T,l,fun i => ?_⟩
  rcases Before.tri (row R i) T with b|e|b
  · exact b
  · exact (t ⟨_,(f i).trans e⟩).elim
  · obtain ⟨j,w⟩ := s i _ b
    exact (t ⟨_,(g i j).trans w⟩).elim

end Inner
#print axioms Inner.Rank.beyond

end IHMS2.Internal.Chart
