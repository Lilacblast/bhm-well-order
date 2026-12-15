import IHMS2Z2.BM4ChartGraphExpressions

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

open Mirror
namespace Word
variable {size : Num M → Num M} {atN : Num M → Num M → Num M}

def Table (T : Obj hM X) (size : Num M → Num M) (atN : Num M → Num M → Num M) :=
  ∀ n, len (row T n) = size n ∧ ∀ i, item (row T n) i = token hM X (atN n i)

theorem display {s : Nat → Nat} {t : Nat → Nat → Nat}
    (d : Unary (M := model hM X) s size) (e : BinaryFn (M := model hM X) t atN) :
    ∃ T : Obj hM X, Table T size atN := by
  let P := fun (n : Num M) (A : Obj hM X) =>
    len A = size n ∧ ∀ i, item A i = token hM X (atN n i)
  have k : Invariant P := by
    intro f U h g
    unfold P
    repeat' first | apply lenDef | apply itemDef | apply d.expr | apply e.expr | code_rule
  apply chooseAll (P := P) k
  intro n
  obtain ⟨R,h⟩ := tabulate (f := fun i => token hM X (atN n i))
    (by apply NumExpr.token;apply e.expr <;> code_solve)
  exact ⟨couple (token hM X (size n)) R,by simp [P,len,item,h]⟩

def NumPad (size : Num M → Num M) (atN : Num M → Num M → Num M) (i j k : Num M) :=
  below k (size i) → below k (size j) ∧ ¬below (atN j k) (atN i k)

def NumLe (size : Num M → Num M) (atN : Num M → Num M → Num M) (i j : Num M) :=
  ∀ k, (∀ l, below l k → NumPad size atN j i l) → NumPad size atN i j k

theorem Table.pad (h : Table T size atN) (i j k : Num M) :
    Pad (Scale.natural hM X) k (row T i) (row T j) ↔ NumPad size atN i j k := by
  have s (a b : Num M) : below a (succ b) ↔ ¬below b a := by
    rw [below_succ hM]
    constructor
    · rintro (l|rfl) p
      · exact below_irrefl hM _ (below_trans hM l p)
      exact below_irrefl hM _ p
    intro r
    exact (below_trichotomy hM a b).elim Or.inl (fun t => Or.inr (t.resolve_right r))
  simp only [Pad,NumPad,(h i).1,(h j).1,(h i).2,(h j).2,Scale.natural,read_token,s]

theorem Table.compare (h : Table T size atN) (i j : Num M) :
    (lex (Scale.natural hM X)).le (row T i) (row T j) ↔ NumLe size atN i j := by
  change (∀ k, (∀ l, below l k → Pad _ l (row T j) (row T i)) →
    Pad _ k (row T i) (row T j)) ↔ _
  simp only [NumLe,h.pad]

end Word
end Inner
#print axioms Inner.Word.display
#print axioms Inner.Word.Table.compare

end IHMS2.Internal.Chart
