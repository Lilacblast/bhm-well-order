import IHMS2Z2.BM4ChartPools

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

variable {D}

theorem Origins.avoid (o : D.Origins O) (s : D.Bad F) (k : Num M) :
    ∃ b, ∀ j, below b j → ¬ O k (row F j) := by
  apply Classical.byContradiction
  intro h
  have d : Closed hM X (fun i => O k (row F i)) := by
    unfold Closed
    apply o.defn <;> code_solve
  have u (b : Num M) : ∃ j, below b j ∧ O k (row F j) := by
    apply Classical.byContradiction
    exact fun g => h ⟨b,fun j l t => g ⟨j,l,t⟩⟩
  obtain ⟨A,a,w⟩ := thin d u
  obtain ⟨B,e⟩ := subseq F A
  exact o.small k B (fun j => by rw [e];exact w j) (D.badSub s a e)

theorem Origins.escape (o : D.Origins O) (s : D.Bad F) :
    ∀ k, ∃ b, ∀ j, below b j → ∀ i, O i (row F j) → below k i := by
  have d : Closed hM X (fun k =>
      ∃ b, ∀ j, below b j → ∀ i, O i (row F j) → below k i) := by
    unfold Closed
    repeat' first | apply o.defn | code_rule
  apply d.ambient.ind hM
  · obtain ⟨b,e⟩ := o.avoid s (zero M)
    refine ⟨b,fun j l i a => ?_⟩
    rcases below_trichotomy hM (zero M) i with t|t|t
    · exact t
    · exact (e _ l (t.symm ▸ a)).elim
    · exact (below_zero hM _ t).elim
  rintro k ⟨b,e⟩
  obtain ⟨c,u⟩ := o.avoid s (succ k)
  obtain ⟨v,l,r⟩ := Limits.above hM b c
  refine ⟨v,fun j p i a => ?_⟩
  have t := e _ (below_trans hM l p) i a
  rcases below_trichotomy hM (succ k) i with w|w|w
  · exact w
  · exact (u _ (below_trans hM r p) (w.symm ▸ a)).elim
  · rcases (below_succ hM _ _).mp w with q|q
    · exact (below_irrefl hM _ (below_trans hM q t)).elim
    · exact (below_irrefl hM k (q ▸ t)).elim

theorem Origins.supply (o : D.Origins O) (l : ∀ i x, P i x → O i x)
    (s : D.Bad F) (e : ∀ j, ∃ i, P i (row F j))
    (k n : Num M) (r : P k (row F n)) : D.Elig P k (row F n) := by
  obtain ⟨b,p⟩ := o.escape s k
  have d : Closed hM X (fun j => below b j ∧ below n j) := by unfold Closed;code_solve
  obtain ⟨t,u,v⟩ := Limits.above hM b n
  obtain ⟨A,a,g⟩ := thin d (fun i => by
    obtain ⟨j,r,w⟩ := Limits.above hM i t
    exact ⟨j,r,below_trans hM u w,below_trans hM v w⟩)
  obtain ⟨B,h⟩ := subseq F A
  refine ⟨r,B,D.badSub s a h,fun i => ?_⟩
  obtain ⟨j,y⟩ := e (get A i)
  rw [h]
  exact ⟨j,y,p _ (g i).1 j (l _ _ y),s _ _ (g i).2⟩

theorem Origins.promote (o : D.Origins O) (l : ∀ i x, P i x → O i x)
    (b : D.Big P) : D.Big (D.Elig P) := by
  obtain ⟨F,s,e⟩ := b
  refine ⟨F,s,fun n => ?_⟩
  obtain ⟨k,r⟩ := e n
  exact ⟨k,o.supply l s e k n r⟩

theorem Origins.some (o : D.Origins O) (l : ∀ i x, P i x → O i x)
    (b : D.Big P) : ∃ i x, D.Elig P i x := by
  obtain ⟨F,_,e⟩ := o.promote l b
  obtain ⟨k,r⟩ := e (zero M)
  exact ⟨k,_,r⟩

end Gap
end Inner

#print axioms Inner.Gap.Origins.promote

end IHMS2.Internal.Chart
