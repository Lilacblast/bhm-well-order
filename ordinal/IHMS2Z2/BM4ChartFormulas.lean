import IHMS2Z2.BM4ChartArguments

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

open OP
variable {E D' : OrdType hM → OrdType hM → OrdType hM → Prop}

namespace Machine
open Ledger
variable {A : Rel hM}

variable {f g : OrdType hM → OrdType hM}
variable {p r : OrdType hM → Prop}

/-- A predicate on an environment, coded by one ordinal. The same finite
    requirements work for every free input simultaneously. -/
structure Scheme (A : Rel hM) (p : OrdType hM → Prop) : Prop where
  defined : PredO p
  code : ∃ K, Can K ∧ ∀ {P cut C}, Reflects (Base A) P cut C → K P →
    ∃ r : OrdType hM → Prop, On (Base A) cut (fun x _ => r x) ∧
      ∀ {x y}, C x y → (p x ↔ r y)

theorem Scheme.congr (a : Scheme A p) (e : ∀ x, p x ↔ r x) : Scheme A r :=
  (funext fun x => propext (e x)) ▸ a

variable [Oracle A]

theorem Scheme.not (a : Scheme A p) : Scheme A (fun x => ¬p x) := by
  obtain ⟨K,u,e⟩ := a.code
  refine ⟨fun i => (a.defined i).not,_,u,?_⟩
  intro P q C h m
  obtain ⟨s,b,k⟩ := e h m
  exact ⟨fun x => ¬s x,On.not (defs A) b,fun i => not_congr (k i)⟩

theorem Scheme.and (a : Scheme A p) (b : Scheme A r) : Scheme A (fun x => p x ∧ r x) := by
  obtain ⟨K,u,e⟩ := a.code
  obtain ⟨L,v,d⟩ := b.code
  refine ⟨fun i => (a.defined i).and (b.defined i),_,u.and v,?_⟩
  rintro P q C h ⟨m,n⟩
  obtain ⟨s,a',k⟩ := e h m
  obtain ⟨t,b',l⟩ := d h n
  exact ⟨fun x => s x ∧ t x,On.and (defs A) a' b',fun i => and_congr (k i) (l i)⟩

theorem Scheme.pull (a : Scheme A p) (b : Arg A f) : Scheme A (fun x => p (f x)) := by
  obtain ⟨K,u,e⟩ := a.code
  obtain ⟨L,v,d⟩ := b.code
  refine ⟨?_,_,u.and v,?_⟩
  · intro B x t
    apply R.use (i := fun v => f (x v)) (p := fun _ => p)
    · exact b.defined (x := x) t.graph
    · exact fun _ j => a.defined j
  rintro P q C h ⟨m,n⟩
  obtain ⟨s,a',k⟩ := e h m
  obtain ⟨t,b',l⟩ := d h n
  exact ⟨fun x => s (t x),b'.pull (defs A) a',fun i => k (l i)⟩

theorem Arg.binary {T : OrdType hM → OrdType hM → Prop} (a : Arg A f) (b : Arg A g)
    (t : PredOO T)
    (s : ∀ {P q C}, Reflects (Base A) P q C → ∃ U, On (Base A) q U ∧
      ∀ {x y u v}, C x u → C y v → (T x y ↔ U u v)) :
    Scheme A (fun x => T (f x) (g x)) := by
  obtain ⟨K,u,e⟩ := a.code
  obtain ⟨L,v,d⟩ := b.code
  refine ⟨?_,_,u.and v,?_⟩
  · intro B x i
    apply PredOO.use t
    · exact a.defined (x := x) i.graph
    · exact b.defined (x := x) i.graph
  rintro P q C h ⟨m,n⟩
  obtain ⟨i,a',k⟩ := e h m
  obtain ⟨j,b',l⟩ := d h n
  obtain ⟨U,t',w⟩ := s h
  exact ⟨fun x => U (i x) (j x),a'.apply₂ b' (defs A) t' (On.all (prim A)),
    fun r => w (k r) (l r)⟩

theorem Arg.eq (a : Arg A f) (b : Arg A g) : Scheme A (fun x => f x = g x) :=
  a.binary (T := Eq) b (fun i j => i.eq j)
    fun h => ⟨_,On.id (prim A),fun i j => h.toCollapse.eq i j⟩

theorem Arg.lt (a : Arg A f) (b : Arg A g) : Scheme A (fun x => ol (f x) (g x)) :=
  a.binary (T := ol) b (fun i j => i.lt j)
    fun h => ⟨_,On.lt (prim A),fun i j => h.lt i j⟩

theorem Arg.read (a : Arg A f) (b : Arg A g) :
    Scheme A (fun x => Eval (Base A) (f x) (g x) (g x)) :=
  a.binary (T := fun x y => Eval (Base A) x y y) b (fun i j => evalDef (defs A) i j j)
    fun h => ⟨_,On.bit (defs A),fun i j => h.eval i j j⟩

theorem Arg.query (a : Arg A f) (b : Arg A g) (n : Nat) :
    Scheme A (fun x => A (tag hM n) (f x) (g x)) :=
  a.binary (T := A (tag hM n)) b (fun i j => prim A (O.const _) i j)
    fun h => ⟨_,On.extra (prim A) (tag hM n),fun i j => Oracle.stable h.toMapHull (h.tagged n) i j⟩

end Machine
#print axioms Machine.Arg.read

end IHMS2.Internal.Chart
