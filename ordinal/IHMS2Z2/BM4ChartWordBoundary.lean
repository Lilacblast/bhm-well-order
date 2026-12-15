import IHMS2Z2.BM4ChartMatrixPromotion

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

/-- An interval ending at e in each column of the word. The cut keeps
    earlier fields, writes e once and discards the remaining fields. -/
structure Band (S : Scale hM X) (e : Obj hM X) (hit : Num M → Obj hM X → Prop) : Prop where
  last : ∀ k x, hit k x → S.le x e
  endpt : ∀ k, hit k e
  rise : ∀ k x y, hit k x → S.le x y → S.le y e → hit k y

def Clear (hit : Num M → Obj hM X → Prop) (A : Obj hM X) (k : Num M) :=
  ∀ j, below j k → ¬hit j (item A j)

def Visible (hit : Num M → Obj hM X → Prop) (A : Obj hM X) (k : Num M) :=
  below k (len A) ∧ Clear hit A k

theorem clearDef (d : Invariant hit) (s : SetExpr X U) (t : NumExpr X f) :
    Form X (fun v => Clear hit (U v) (f v)) := by
  unfold Clear
  repeat' first | apply d | apply itemDef | code_rule

theorem visDef (d : Invariant hit) (s : SetExpr X U) (t : NumExpr X f) :
    Form X (fun v => Visible hit (U v) (f v)) := by
  unfold Visible
  repeat' first | apply clearDef d | apply lenDef | code_rule

theorem Visible.down (v : Visible hit A k) (l : below n k) :
    Visible hit A n :=
  ⟨below_trans hM l v.1,fun j t => v.2 j (below_trans hM t l)⟩

def EndAt (hit : Num M → Obj hM X → Prop) (A : Obj hM X) (k : Num M) :=
  ∀ i, below i k ↔ Visible hit A i

theorem existsEnd (d : Invariant hit) (A : Obj hM X) : ∃ k, EndAt hit A k := by
  have f : Closed hM X (fun k => ¬Visible hit A k) := by
    unfold Closed
    apply Scheme.not
    apply visDef d <;> code_solve
  obtain ⟨k,p,q⟩ := f.ambient.min hM ⟨len A,fun v => below_irrefl hM _ v.1⟩
  refine ⟨k,fun i => ⟨fun t => Classical.byContradiction (q _ t),fun v => ?_⟩⟩
  rcases below_trichotomy hM i k with l|l|l
  · exact l
  · subst i;exact (p v).elim
  exact (p (v.down l)).elim

noncomputable def size (hit : Num M → Obj hM X → Prop) (A : Obj hM X) :=
  if p : ∃ k, EndAt hit A k then Classical.choose p else zero M

theorem sizeEq (d : Invariant hit) (A : Obj hM X) : EndAt hit A (size hit A) := by
  rw [size,dif_pos (existsEnd d A)]
  exact Classical.choose_spec (existsEnd d A)

theorem endIff (d : Invariant hit) (A : Obj hM X) (k : Num M) :
    size hit A = k ↔ EndAt hit A k := by
  refine ⟨fun t => t ▸ sizeEq d A,fun p => ?_⟩
  rcases below_trichotomy hM (size hit A) k with l|l|l
  · exact (below_irrefl hM _ ((sizeEq d A _).mpr ((p _).mp l))).elim
  · exact l
  exact (below_irrefl hM _ ((p _).mpr ((sizeEq d A _).mp l))).elim

theorem sizeDef (d : Invariant hit) : Weight (size hit) := by
  intro U a
  apply NumExpr.ofGraph
  apply Scheme.congr (p := fun v => EndAt hit (U (fst v)) (number (snd v)))
  · unfold EndAt
    repeat' first | apply visDef d | code_rule
  exact fun _ => (endIff d _ _).symm

noncomputable def output (e : Obj hM X) (hit : Num M → Obj hM X → Prop)
    (k : Num M) (x : Obj hM X) := if hit k x then e else x

noncomputable def clip (e : Obj hM X) (hit : Num M → Obj hM X → Prop) (A : Obj hM X) :=
  couple (token hM X (size hit A)) (array (fun i => output e hit i (item A i)))

theorem clipDef (e : Obj hM X) (d : Invariant hit) : Action (clip e hit) := by
  intro U a
  unfold clip
  apply SetExpr.couple
  · repeat' first | apply sizeDef d | code_rule
  apply SetExpr.arrayOf (f := fun v i => output e hit i (item (U v) i))
  unfold output
  repeat' first | apply SetExpr.branch | apply d | apply itemDef | code_rule

theorem live (e : Obj hM X) (d : Invariant hit) (A : Obj hM X) (k : Num M) :
    below k (len (clip e hit A)) ↔ Visible hit A k := by
  simpa only [clip,len,left_couple,read_token] using sizeEq d A k

theorem atPos (e : Obj hM X) (d : Invariant hit) (A : Obj hM X) (k : Num M) :
    item (clip e hit A) k = output e hit k (item A k) := by
  rw [item,clip,right_couple]
  apply arrayRow
  unfold output
  repeat' first | apply SetExpr.branch | apply d | apply itemDef | code_rule

end Boundary
end Inner
#print axioms Inner.Boundary.live
#print axioms Inner.Boundary.clipDef

end IHMS2.Internal.Chart
