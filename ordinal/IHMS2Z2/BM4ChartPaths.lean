import IHMS2Z2.BM4ChartGap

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

variable {step : Obj hM X → Obj hM X → Prop} {P Q : Obj hM X → Prop}
variable {A B C Y Z : Obj hM X}

def Path (step : Obj hM X → Obj hM X → Prop) (P : Obj hM X → Prop)
    (A B : Obj hM X) :=
  ∃ (R : Obj hM X) (n : Num M), row R (zero M) = A ∧ row R (succ n) = B ∧
    ∀ i, below i (succ n) →
      step (row R i) (row R (succ i)) ∧ (i = zero M ∨ P (row R i))

namespace Path

theorem defn (a : Binary step) (b : Query P) : Binary (Path step P) := by
  intro U V u v
  unfold Path
  repeat' first | apply a | apply b | code_rule

theorem one (e : step A B) : Path step P A B := by
  obtain ⟨R,r,_⟩ := patch A (zero M) A
  obtain ⟨S,s,w⟩ := patch R (succ (zero M)) B
  have t := (w _ (below_ne hM (self_succ hM _))).trans r
  refine ⟨S,zero M,t,s,fun i l => ?_⟩
  have d := ((below_succ hM _ _).mp l).resolve_left (below_zero hM _)
  rw [d,t,s]
  exact ⟨e,.inl rfl⟩

theorem snoc (a : Path step P A B) (k : P B) (e : step B C) : Path step P A C := by
  obtain ⟨R,n,r,s,g⟩ := a
  obtain ⟨S,t,w⟩ := patch R (succ (succ n)) C
  refine ⟨S,succ n,(w _ (below_ne hM (zero_below hM _))).trans r,t,fun i l => ?_⟩
  rw [w i (below_ne hM l)]
  rcases (below_succ hM _ _).mp l with u|u
  · rw [w _ (below_ne hM (succ_mono (hM := hM) u))]
    exact g i u
  · rw [u,s,t]
    exact ⟨e,.inr k⟩

theorem map (a : Path step P A B) (f : ∀ x, P x → Q x) : Path step Q A B := by
  obtain ⟨R,n,r,s,g⟩ := a
  exact ⟨R,n,r,s,fun i h => ⟨(g i h).1,((g i h).2.imp_right (f _))⟩⟩

theorem fold (a : Path step P A B) (d : Query Q)
    (start : ∀ x, step A x → Q x)
    (more : ∀ x y, Q x → P x → step x y → Q y) : Q B := by
  obtain ⟨R,n,r,s,g⟩ := a
  have c : Closed hM X (fun j => below j (succ n) → Q (row R (succ j))) := by
    unfold Closed
    repeat' first | apply d | code_rule
  have t := c.ambient.ind hM (fun l => start _ (r ▸ (g _ l).1)) (by
    intro j ih l
    have w := g _ l
    have b := below_trans hM (self_succ hM _) l
    exact more _ _ (ih b) (w.2.resolve_left (Ne.symm (below_ne hM (zero_below hM _)))) w.1)
  exact s ▸ t n (self_succ hM _)

theorem append (a : Path step P A B) (k : P B) (b : Path step P B C)
    (r : Binary step) (d : Query P) : Path step P A C := by
  have c : Query (Path step P A) := by
    intro _ _
    apply defn r d <;> code_solve
  exact b.fold c (fun _ e => a.snoc k e) (fun _ _ p w e => p.snoc w e)

theorem drops {mass : Obj hM X → Num M} (a : Path step P A B) (d : Weight mass)
    (r : ∀ {x y}, step x y → below (mass y) (mass x)) : below (mass B) (mass A) := by
  apply a.fold (Q := fun y => below (mass y) (mass A))
  · intro _ _
    repeat' first | apply d | code_rule
  · exact fun _ h => r h
  exact fun _ _ t _ h => below_trans hM (r h) t

end Path
end Inner

#print axioms Inner.Path.append
#print axioms Inner.Path.drops

end IHMS2.Internal.Chart
