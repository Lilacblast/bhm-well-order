import IHMS2Z2.BM4ChartRowPatch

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

namespace Gap
variable (D : Gap hM X)
variable {A B C F Y Z : Obj hM X}
variable {O P Q : Pool hM X}

theorem prepend (l : D.Least P n T) (s : D.Solved (D.After P n T)) :
    D.Solved P := by
  obtain ⟨R,m,p⟩ := s
  obtain ⟨S,w,e⟩ := patch R n (D.free T)
  have prev (j : Num M) (h : row S j ≠ D.vacant) (f : j ≠ n) :
      below n j := p.later j (by rw [←e j f];exact h)
  have left (i j : Num M) (u : below i j) (a : row S i ≠ D.vacant) :
      below n j := by
    by_cases d : i = n
    · exact d ▸ u
    exact below_trans hM (prev i a d) u
  refine ⟨S,n,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j h
    by_cases f : j = n
    · rw [f,w,D.eval]
      exact l.1
    rw [e j f] at h ⊢
    exact p.next j h
  · intro i j u a b
    have f := Ne.symm (below_ne hM (left i j u a))
    rw [e j f] at b ⊢
    by_cases d : i = n
    · rw [d,w,D.eval]
      exact (p.src j b).1.2.2
    rw [e i d] at a ⊢
    exact p.bad i j u a b
  · intro i j z u a g
    have f := Ne.symm (below_ne hM (left i j u a))
    unfold Offers at g
    rw [e j f] at g
    by_cases d : i = n
    · rw [d,w,D.eval]
      exact p.guard l j (D.present g) z g
    rw [e i d] at a ⊢
    exact p.safe i j z u a g
  · intro i z h
    by_cases f : i = n
    · rw [f,w,D.eval]
      exact l.2 i z (D.eligMono (fun _ _ g => g.1) h)
    rw [e i f]
    exact p.bound _ _ (p.restore l e (prev i (D.present h.1.2) f) h)
  · apply D.bigMono (P := D.Offers R) _ p.live
    intro i z g
    have t := Ne.symm (below_ne hM (p.later _ (D.present g)))
    unfold Offers
    rw [e i t]
    exact g
  · exact ⟨_,w⟩
  · intro i u
    apply Classical.byContradiction
    intro h
    exact below_irrefl hM i (below_trans hM u (prev i h (below_ne hM u)))

end Gap
end Inner

#print axioms Inner.Gap.prepend

end IHMS2.Internal.Chart
