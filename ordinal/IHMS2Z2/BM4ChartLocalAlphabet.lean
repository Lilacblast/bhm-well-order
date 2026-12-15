import IHMS2Z2.BM4ChartBoardPairing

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

namespace Letter
variable {i j k : Num M}

theorem diffLE (hM : Theory.Models M Z2) (i j : Num M) :
    (¬below j (succ i)) ↔ below i j := by
  rw [below_succ hM]
  constructor
  · intro a
    rcases below_trichotomy hM i j with b|b|b
    · exact b
    · exact (a (.inr b.symm)).elim
    exact (a (.inl b)).elim
  rintro a (d|d)
  · exact below_irrefl hM _ (below_trans hM a d)
  exact below_ne hM a d.symm

theorem eqLE (hM : Theory.Models M Z2) (i j : Num M) :
    (below i (succ j) ∧ below j (succ i)) ↔ i = j := by
  constructor
  · rintro ⟨a,b⟩
    exact ((below_succ hM _ _).mp a).resolve_left (fun h => (diffLE hM i j).mpr h b)
  rintro rfl
  exact ⟨self_succ hM _,self_succ hM _⟩

theorem localLT (A B : Obj hM X) :
    (localOrder hM X).Lt A B ↔ below (kind A) (kind B) ∨
      kind A = kind B ∧ (below (index A) (index B) ∨
      index A = index B ∧ below (payload A) (payload B)) := by
  change (¬(alphabet _).le B A) ↔ _
  rw [describe]
  change (¬(below (kind B) (succ (kind A)) ∧ (below (kind A) (succ (kind B)) →
    below (index B) (succ (index A)) ∧ (below (index A) (succ (index B)) →
     below (payload B) (succ (payload A)))))) ↔ _
  constructor
  · intro a
    by_cases u : below (kind B) (succ (kind A))
    · have c : below (kind A) (succ (kind B)) :=
        Classical.byContradiction fun d => a ⟨u,fun k => (d k).elim⟩
      refine .inr ⟨(eqLE hM ..).mp ⟨c,u⟩,?_⟩
      by_cases v : below (index B) (succ (index A))
      · have t : below (index A) (succ (index B)) :=
          Classical.byContradiction fun z => a ⟨u,fun _ => ⟨v,fun l => (z l).elim⟩⟩
        exact .inr ⟨(eqLE hM ..).mp ⟨t,v⟩,(diffLE hM ..).mp fun l => a ⟨u,fun _ => ⟨v,fun _ => l⟩⟩⟩
      exact .inl ((diffLE hM ..).mp v)
    exact .inl ((diffLE hM ..).mp u)
  rintro (l|⟨e,l|⟨u,l⟩⟩) ⟨d,t⟩
  · exact (diffLE hM ..).mpr l d
  · exact (diffLE hM ..).mpr l (t ((eqLE hM ..).mpr e).1).1
  exact (diffLE hM ..).mpr l ((t ((eqLE hM ..).mpr e).1).2 ((eqLE hM ..).mpr u).1)

end Letter
end Inner
#print axioms Inner.Letter.localLT

end IHMS2.Internal.Chart
