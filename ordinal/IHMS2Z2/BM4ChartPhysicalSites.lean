import IHMS2Z2.BM4ChartSiteActions
import IHMS2.ConcreteLink

namespace IHMS2.Internal.Chart

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4
open DiagramFormula (N S NT ST)
open Z2BM4.DiagramColumns (Num Real member column below pair zero succ)
open Z2BM4.DiagramPairing (below_trans below_irrefl below_trichotomy)
variable {M : Structure.{0,0,0,0} sig} {B F G : SortContext sig} {s t : sig.SortSymbol}

namespace Arithmetic
open Mirror FiniteRules
variable {D : Type}

open IHMS2.Copies IHMS2.Marked IHMS2.Field IHMS2.Field.Letter
open IHMS2.Spine IHMS2.Link

/-- A numerical implementation of finite tables with a default zero.
    A table is allowed to contain data past the active physical interval. -/
structure Tables where
  join : Nat → Nat → Nat
  one : Nat → Nat
  two : Nat → Nat
  nth : Nat → Nat → Nat
  first : ∀ i j, one (join i j) = i
  second : ∀ i j, two (join i j) = j
  split : ∀ x, join (one x) (two x) = x
  blank : join 0 0 = 0
  ends : ∀ t, ∃ n, ∀ i j, n ≤ i ∨ n ≤ j → nth t (join i j) = 0
  write : ∀ (g : Nat → Nat → Nat) n, (∀ i j, n ≤ i ∨ n ≤ j → g i j = 0) →
    ∃ t, ∀ i j, nth t (join i j) = g i j

namespace Tables
variable (K : Tables)
variable {p q i j k h l w x y z n r : Nat}

def ops : Ops Nat := ⟨id,(· < ·),(· + ·),(· * ·),Nat.succ,K.join,K.one,K.two,K.nth⟩
theorem ordinary : standard K.ops := ⟨rfl,rfl,rfl,rfl,rfl⟩

def E (w p : Nat) : Layout := ⟨w,K.ops.width p,K.ops.span p⟩
def letter (u : Nat) := match K.one u with
  | 0 => num (K.two u)
  | n+1 => Letter.tag n (K.two u)
def T (p : Nat) : Sheet := fun i x => K.letter (K.ops.cell p i x)

@[simp] theorem atNumber (n) : K.letter (K.join 0 n) = num n := by
  rw [letter,K.first,K.second]
@[simp] theorem atTag (i n) : K.letter (K.join (i+1) n) = Letter.tag i n := by
  rw [letter,K.first,K.second]
@[simp] theorem atBlank : K.letter 0 = num 0 := by
  conv => lhs;rw [←K.blank]
  exact K.atNumber _

theorem origin (p) : Marked.plain (K.T p) := by
  intro i x
  unfold T letter
  split <;> trivial

theorem pointAt (p x) :
    K.ops.root (K.ops.point p x) = x ∧ K.ops.layout (K.ops.point p x) = K.ops.layout p ∧
    K.ops.floor (K.ops.point p x) = K.ops.floor p ∧
    K.T (K.ops.point p x) = K.T p := by
  simp only [Ops.point,Ops.root,Ops.layout,Ops.floor,ops,
    K.first,K.second]
  refine ⟨trivial,trivial,trivial,?_⟩
  funext j i
  simp only [T,Ops.cell,Ops.data,ops,K.first]

theorem numberIff (p i x) :
    K.ops.plain p i x ↔ 0 < keys (K.T p) i x := by
  change K.one _ = 0 ↔ 0 < key (K.letter _)
  rw [letter]
  cases K.one (K.ops.cell p i x) <;> simp [key]

theorem smallerIff (s t : Nat) :
    K.ops.smaller s t ↔ key (K.letter s) < key (K.letter t) := by
  simp only [Ops.smaller,ops,id,letter]
  cases K.one s <;> cases K.one t <;> simp [key] <;> omega

theorem pathIff (p h x z) :
    K.ops.On p h x z ↔ x ∈ path (keys (K.T p)) h z := by
  induction h generalizing x with
  | zero => rw [Ops.On,path];change x < z ∨ x = z ↔ _;simp;omega
  | succ j ih =>
    rw [Ops.On]
    constructor
    · rintro ⟨a,b⟩
      apply keepRoot ((ih _).mp a)
      intro u t l
      exact (K.smallerIff ..).mp (b u ((ih _).mpr t) l)
    intro u
    exact ⟨(ih _).mpr (mem_of_records u),fun i v l =>
      (K.smallerIff ..).mpr (insideRank u ((ih _).mp v) l)⟩

theorem gateIff (p j x z) :
    K.ops.gate p j x z ↔ Marked.gate (keys (K.T p)) j x z := by
  unfold Ops.gate Marked.gate Ops.rises
  simp only [K.pathIff,K.smallerIff]
  rfl

theorem supportIff (w p h z) : K.ops.active p h z ↔ support (K.E w p) (K.T p) h (K.ops.root p) z := by
  unfold Ops.active
  simp only [K.pathIff,K.numberIff]
  rfl

end Tables
end Arithmetic

#print axioms Arithmetic.Tables.pathIff
#print axioms Arithmetic.Tables.supportIff

end IHMS2.Internal.Chart
