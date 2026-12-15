import IHMS2Z2.BM4ChartRootLabels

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

namespace Stamp

def Valid (s : Obj hM X) := Rank (left s)

def Book (E I : Obj hM X → Obj hM X → Prop) (s y : Obj hM X) :=
  Well E (Images I (right s)) ∧ Images I (right s) y

def Pays (E I : Obj hM X → Obj hM X → Prop) (x s : Obj hM X) :=
  ∀ y, I x y → Book E I s y

theorem validDef : Query (@Valid M hM X) := by
  intro _ _
  unfold Valid
  apply SetExpr.rank
  repeat' pair_rule

theorem bookDef (d : Binary E) (e : Binary H) : Binary (Book E H) := by
  intro _ _ _ _
  unfold Book
  apply Scheme.and
  · apply wellByFamily d (imagesDef e)
    repeat' pair_rule
  apply imagesDef e <;> repeat' pair_rule

theorem payDef (d : Binary E) (e : Binary H) : Binary (Pays E H) := by
  intro _ _ _ _
  unfold Pays
  repeat' first | apply bookDef d e | apply e | code_rule

theorem bookWell (s : Obj hM X) : Well E (Book E H s) := by
  intro F h
  exact (h (zero M)).1 F (fun i => (h i).2)

theorem beyondOne (a : Rank A) : ∃ B, Rank B ∧ Before A B := by
  obtain ⟨F,w⟩ := tabulate (f := fun _ => A) (by code_solve)
  obtain ⟨B,k,b⟩ := Rank.beyond F (by intro i;rw [w];exact a)
  exact ⟨B,k,by simpa only [w] using b (zero M)⟩

theorem collective {f : Obj hM X → Obj hM X} (d : Action f)
    (a : ∀ i, Rank (f (row F i))) (w : Well E (Images H F)) :
    ∃ s b, Valid s ∧ Rank b ∧ Before (left s) b ∧
      (∀ y, Book E H s y ↔ Images H F y) ∧
      ∀ i, Before (f (row F i)) (left s) ∧ Pays E H (row F i) s := by
  obtain ⟨Y,u⟩ := tabulate (f := fun i => f (row F i)) (by apply d;code_solve)
  obtain ⟨B,k,v⟩ := Rank.beyond Y (by intro i;rw [u];exact a i)
  obtain ⟨C,c,t⟩ := beyondOne k
  refine ⟨couple B F,C,?_,c,?_,?_,?_⟩
  · rw [Valid,left_couple];exact k
  · rw [left_couple];exact t
  · intro y
    rw [Book,right_couple]
    exact ⟨And.right,fun l => ⟨w,l⟩⟩
  · intro i
    rw [left_couple]
    refine ⟨by rw [←u];exact v i,?_⟩
    intro y l
    rw [Book,right_couple]
    exact ⟨w,_,l⟩

theorem single (a : Rank A) (w : Well E (H B)) :
    ∃ s b, Valid s ∧ Rank b ∧ Before (left s) b ∧
      Before A (left s) ∧ Pays E H B s := by
  obtain ⟨F,v⟩ := tabulate (f := fun _ => B) (by code_solve)
  have t : Well E (Images H F) := by
    apply w.mono
    rintro x ⟨i,e⟩
    rw [v] at e
    exact e
  obtain ⟨s,b,r,c,u,_,l⟩ := collective (f := fun _ => A) (by intro _ _;code_solve)
    (fun _ => a) t
  exact ⟨s,b,r,c,u,by simpa only [v] using l (zero M)⟩

end Stamp
end Inner

#print axioms Inner.Stamp.collective
#print axioms Inner.Stamp.single

end IHMS2.Internal.Chart
