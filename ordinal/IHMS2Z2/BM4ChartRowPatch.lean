import IHMS2Z2.BM4ChartNoLeast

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

theorem join {p : Num M → Prop} (d : Closed hM X p) (R S : Obj hM X) :
    ∃ T, (∀ i, p i → row T i = row R i) ∧ ∀ i, ¬p i → row T i = row S i := by
  let P := fun i Y => (p i → Y = row R i) ∧ (¬p i → Y = row S i)
  have c : Invariant P := by
    intro _ _ _ _
    unfold P
    repeat' first | apply d.atNum | code_rule
  obtain ⟨T,e⟩ := chooseAll (P := P) c (by
    intro i
    by_cases h : p i
    · exact ⟨row R i,fun _ => rfl,fun s => (s h).elim⟩
    · exact ⟨row S i,fun s => (h s).elim,fun _ => rfl⟩)
  exact ⟨T,fun i => (e i).1,fun i => (e i).2⟩

theorem patch (R : Obj hM X) (n : Num M) (S : Obj hM X) :
    ∃ T, row T n = S ∧ ∀ i, i ≠ n → row T i = row R i := by
  have d : Closed hM X (fun i => i = n) := by unfold Closed; code_solve
  obtain ⟨U,u⟩ := tabulate (f := fun _ => S) (by code_solve)
  obtain ⟨T,a,b⟩ := join d U R
  exact ⟨T,(a n rfl).trans (u n),b⟩

theorem splitAt (n : Num M) (R S : Obj hM X) :
    ∃ T, (∀ i, below i n → row T i = row R i) ∧ ∀ i, ¬below i n → row T i = row S i :=
  join (p := fun i => below i n) (by unfold Closed; code_solve) R S

theorem below_ne (hM : Theory.Models M Z2) (l : below n m) : n ≠ m := by
  rintro rfl
  exact below_irrefl hM _ l

namespace Gap
variable {D : Gap hM X} {P : Pool hM X} {x : Obj hM X}

theorem Piece.later (p : D.Piece (D.After P n x) R m)
    (i : Num M) (h : row R i ≠ D.vacant) : below n i :=
  (p.src _ h).1.2.1

theorem Piece.next (p : D.Piece (D.After P n x) R m)
    (i : Num M) (h : row R i ≠ D.vacant) :
    D.Elig P i (D.val (row R i)) :=
  D.eligMono (fun _ _ a => a.1) (p.src _ h)

theorem Piece.guard (p : D.Piece (D.After P n x) R m) (l : D.Least P n x)
    (i : Num M) (h : row R i ≠ D.vacant) (z : Obj hM X) (g : D.Offers R i z) :
    ¬D.E x z :=
  fun e => (p.src _ h).1.2.2 (D.absorb e (D.sub g) (l.2 i _ (p.next i h)))

theorem Piece.restore (p : D.Piece (D.After P n x) R m) (l : D.Least P n x)
    (w : ∀ i, i ≠ n → row S i = row R i) (b : below n i')
    (a : D.Elig (D.Meet P S) i' T) : D.Elig (D.Meet (D.After P n x) R) i' T := by
  have r (i z) (u : below n i) (v : D.Meet P S i z) :
      D.Meet (D.After P n x) R i z := by
    have g := v.2
    unfold Offers at g
    rw [w _ (Ne.symm (below_ne hM u))] at g
    exact ⟨⟨v.1,u,p.guard l i (D.present g) z g⟩,g⟩
  exact ⟨r _ _ b a.1,D.bigMono (fun j y t =>
    ⟨r j y (below_trans hM b t.2.1) t.1,t.2⟩) a.2⟩

end Gap
end Inner
#print axioms Inner.Gap.Piece.restore

end IHMS2.Internal.Chart
