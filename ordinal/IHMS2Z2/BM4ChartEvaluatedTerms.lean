import IHMS2Z2.BM4ChartMirror

namespace IHMS2.Internal.Chart

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4
open DiagramFormula (N S NT ST)
open Z2BM4.DiagramColumns (Num Real member column below pair zero succ)
open Z2BM4.DiagramPairing (below_trans below_irrefl below_trichotomy)
variable {M : Structure.{0,0,0,0} sig} {B F G : SortContext sig} {s t : sig.SortSymbol}

open DiagramFormula (numberQuantifiers)
namespace Mirror
variable {x y z : Val fullModel B → Nat} {a b c : Val M B → Num M}
variable {p q : Val fullModel B → Prop} {u w : Val M B → Prop}

/-- A pair of substitutions that sends each numerical variable to a
    common object-language term. -/
def Inputs (f : Val fullModel F → Val fullModel B) (g : Val M F → Val M B) :=
  ∀ {x : Val fullModel B → Nat} {a : Val M B → Num M},
    Twin x a → Twin (fun v => x (f v)) (fun v => a (g v))

def Value (x : Val fullModel B → Nat) (a : Val M B → Num M) :=
  ∀ ⦃F : SortContext sig⦄ ⦃f : Val fullModel F → Val fullModel B⦄ ⦃g : Val M F → Val M B⦄,
    Inputs f g → ∀ {y : Val fullModel F → Nat} {b : Val M F → Num M},
      Twin y b → Law (fun v => x (f v) = y v) (fun v => a (g v) = b v)

theorem Inputs.id : Inputs (fun v : Val fullModel B => v) (fun v : Val M B => v) :=
  fun t => t

theorem Inputs.up {f : Val fullModel F → Val fullModel B} {g : Val M F → Val M B}
    (e : Inputs f g) :
    Inputs (fun v : Val fullModel (N::F) => f (tl v)) (fun v : Val M (N::F) => g (tl v)) :=
  fun i => (e i).up

theorem Value.subst {f : Val fullModel F → Val fullModel B} {g : Val M F → Val M B}
    (d : Value x a) (e : Inputs f g) :
    Value (fun v => x (f v)) (fun v => a (g v)) := by
  intro G u v k y b r
  exact d (f := fun t => f (u t)) (g := fun t => g (v t)) (fun i => k (e i)) r

theorem Twin.value (h : Twin x a) : Value x a := by
  intro F f g e y b t
  exact (e h).eq t

theorem Value.top : Value (fun v : Val fullModel (N::B) => hd v) (fun v : Val M (N::B) => hd v) :=
  Twin.value Twin.top

theorem Value.up (h : Value x a) :
    Value (fun v : Val fullModel (N::B) => x (tl v)) (fun v : Val M (N::B) => a (tl v)) := by
  intro F f g e y b t
  exact h (f := fun v => tl (f v)) (g := fun v => tl (g v)) (fun i => e i.up) t

theorem Value.bind (h : Value x a)
    {r : Val fullModel B → Nat → Prop} {s : Val M B → Num M → Prop}
    (d : Law (fun v : Val fullModel (N::B) => r (tl v) (hd v))
      (fun v : Val M (N::B) => s (tl v) (hd v))) :
    Law (fun v => r v (x v)) (fun v => s v (a v)) := by
  have w := h (Inputs.up Inputs.id) Twin.top
  have e := Law.ex (f := fun v n => x v = n ∧ r v n) (g := fun v n => a v = n ∧ s v n)
    (w.and d)
  exact e.congr (fun v => by simp) (fun v => by simp)

theorem Value.eq (h : Value x a) (k : Value y b) :
    Law (fun v => x v = y v) (fun v => a v = b v) :=
  k.bind (r := fun v n => x v = n) (s := fun v n => a v = n) (h Inputs.id.up Twin.top)

theorem Value.two (h : Value x a) (k : Value y b)
    {r : Val fullModel B → Nat → Nat → Prop} {s : Val M B → Num M → Num M → Prop}
    (d : Law (fun v : Val fullModel (N::N::B) => r (tl (tl v)) (hd (tl v)) (hd v))
      (fun v : Val M (N::N::B) => s (tl (tl v)) (hd (tl v)) (hd v))) :
    Law (fun v => r v (x v) (y v)) (fun v => s v (a v) (b v)) := by
  apply h.bind (r := fun v n => r v n (y v)) (s := fun v n => s v n (b v))
  exact k.up.bind (r := fun v n => r (tl v) (hd v) n)
    (s := fun v n => s (tl v) (hd v) n) d

theorem Value.lt (h : Value x a) (k : Value y b) :
    Law (fun v => x v < y v) (fun v => below (a v) (b v)) :=
  h.two k (r := fun _ n i => n < i) (s := fun _ n i => below n i) (Twin.top.up.lt Twin.top)

end Mirror
#print axioms Mirror.Value.bind
#print axioms Mirror.Value.lt

end IHMS2.Internal.Chart
