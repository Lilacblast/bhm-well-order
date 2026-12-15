import IHMS2Z2.BM4ChartOldRestoration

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

open Letter
variable {w h j : Nat} {a b P Q : Obj hM X}

def Raw (A : Obj hM X) :=
  ∀ k, below k (len A) → (∃ s n, item A k = mark s n) ∨ ∃ n, item A k = num hM X n

theorem rawTable (p : Grid.Plain P A) : Raw (Tape.printWord P A) := by
  intro k l
  rw [Tape.size] at l
  rw [Tape.look]
  rcases p k l with ⟨i,n,_,e⟩|⟨n,e⟩
  · exact .inl ⟨_,n,by rw [e,ticketRender]⟩
  exact .inr ⟨n,by rw [e,numRender]⟩

theorem noStop (p : Raw B) (v : below k (len B)) :
    ¬ (order hM X).Tie (item B k) (stop hM X) := by
  rcases p k v with ⟨s,n,e⟩|⟨n,e⟩
  · rw [e];exact fun t => markStop s n t.2
  rw [e];exact fun t => stopNum hM X n t.1

theorem rawShort (p : Raw A) : Same (short A) A := by
  have r (k) (l : below k (len A)) : ¬ Hit 0 0 (stop hM X) k (item A k) := by
    rcases p k l with ⟨s,n,e⟩|⟨n,e⟩
    · rw [e,markHit,RowBelow];exact fun u => u.1
    rw [e];exact numSafe _ _ _ _ _
  intro i
  unfold short cut
  rw [live _ (hitTest _ _ _),atPos _ (hitTest _ _ _)]
  exact ⟨⟨fun u => u.1,fun l => ⟨l,fun j t => r j (below_trans hM t l)⟩⟩,
    fun u => if_neg (r _ u.1)⟩

theorem markShortStop (z : Hit 0 0 (stop hM X) k A) (s : Obj hM X) (n : Num M) :
    (order hM X).Lt (mark s n) A := by
  apply kindLT
  rw [mark,kind_field]
  rcases below_trichotomy hM (zero M) (kind A) with e|e|e
  · exact e
  · exact (show False from (by simpa [RowBelow] using (z.2 e.symm).1)).elim
  exact (below_zero hM _ e).elim

theorem fieldSep (p : Raw B) (v : below k (len B)) (x : Obj hM X) :
    let o := order hM X
    let y := output (stop hM X) (Hit 0 0 (stop hM X)) k x
    (o.le x (item B k) ↔ o.le y (item B k)) ∧
    (o.le (item B k) x ↔ o.le (item B k) y) := by
  dsimp only [output]
  split
  · rename_i r
    rcases p _ v with ⟨s,n,e⟩|⟨n,e⟩
    · rw [e]
      have l := markShortStop r s n
      have t := markStop s n
      exact ⟨iff_of_false l t,iff_of_true ((order hM X).ltToLe l) ((order hM X).ltToLe t)⟩
    rw [e]
    have l := stopNum hM X n
    have t := (order hM X).tr r.1 ((order hM X).ltToLe l)
    exact ⟨iff_of_true t ((order hM X).ltToLe l),
      iff_of_false (fun d => l ((order hM X).tr d r.1)) l⟩
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem cleanBefore (p : Raw B) (r : (columns (order hM X)).EqualUntil A B k) :
    Clear (Hit 0 0 (stop hM X)) A k ∨ ¬below k (len A) := by
  by_cases f : below k (len A)
  · left
    intro j v u
    have d : Pad (order hM X) j A B ∧ Pad (order hM X) j B A := r j v
    obtain ⟨a,b⟩ := d.1 (below_trans hM v f)
    have e := (d.2 a).2
    rcases p _ a with ⟨s,n,l⟩|⟨n,l⟩
    · rw [l] at b;exact markShortStop u s n b
    rw [l] at e;exact stopNum hM X n ((order hM X).tr e u.1)
  exact .inr f

theorem separate (p : Raw B) (A : Obj hM X) :
    let d := lex (order hM X)
    (d.le A B ↔ d.le (short A) B) ∧ (d.le B A ↔ d.le B (short A)) := by
  have f (k) (r : (columns (order hM X)).EqualUntil A B k) :
      (Pad (order hM X) k A B ↔ Pad (order hM X) k (short A) B) ∧
      (Pad (order hM X) k B A ↔ Pad (order hM X) k B (short A)) := by
    have f : below k (len (short A)) ↔ below k (len A) :=
      (live _ (hitTest _ _ _) A k).trans ⟨fun q => q.1,
        fun q => ⟨q,(cleanBefore p r).resolve_right (fun g => g q)⟩⟩
    unfold Pad
    rw [f,show item (short A) k = _ from atPos _ (hitTest _ _ _) A k]
    by_cases t : below k (len B)
    · have d := fieldSep p t (item A k)
      rw [d.1,d.2]
      exact ⟨Iff.rfl,Iff.rfl⟩
    simp [t]
  exact ⟨congrLE _ _ f,congrLE _ _ (fun k r =>
    let g := f k (fun i l => ⟨(r _ l).2,(r _ l).1⟩)
    ⟨g.2,g.1⟩)⟩

end Boundary
end Inner
#print axioms Inner.Boundary.rawShort
#print axioms Inner.Boundary.separate

end IHMS2.Internal.Chart
