import IHMS2Z2.BM4ChartLibrary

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

variable {cut : OrdType hM} {p r s : OrdType hM → OrdType hM → Prop}

variable {f g : OrdType hM → OrdType hM}

variable {P : OrdType hM → Prop} {C : OrdType hM → OrdType hM → Prop}

class Oracle (A : Rel hM) : Prop where
  defined : PredOOO A
  stable : Stable A

theorem prim (A : Rel hM) [Oracle A] : PredOOO A := Oracle.defined
theorem defs (A : Rel hM) [Oracle A] : PredOOO (Base A) := baseDef (prim A)

variable [Oracle A]

omit [Oracle A] in
theorem Computes.follow (a : Computes A cut f) (b : Computes A cut g) (d : PredOOO A) :
    Computes A cut (fun x => g (f x)) :=
  ⟨a.pull d b.graph,fun t => b.bound (a.bound t)⟩

theorem Computes.tuple (a : Computes (Base A) cut f) (b : Computes (Base A) cut g)
    (s : ∀ {x y}, ol x cut → ol y cut → ol (pack x y) cut) :
    Computes (Base A) cut (fun x => pack (f x) (g x)) := by
  refine ⟨?_,fun t => s (a.bound t) (b.bound t)⟩
  apply (On.and (defs A) (a.pull (defs A) (On.rev (defs A) (On.left (prim A))))
    (b.pull (defs A) (On.rev (defs A) (On.right (prim A))))).change
  intro x _ y _
  constructor
  · rintro ⟨i,j⟩
    rw [←i,←j,rebuild]
  · intro e
    rw [←e,first,second]
    exact ⟨rfl,rfl⟩

/-- A unary term on packed environments. Each occurrence of a fixed
    parameter is transported via the same hull as the input. -/
structure Arg (A : Rel hM) (f : OrdType hM → OrdType hM) : Prop where
  defined : ∀ {B : SortContext sig} {x : Val M B → OrdType hM}, R x → R (fun v => f (x v))
  code : ∃ K, Can K ∧ ∀ {P cut C}, Reflects (Base A) P cut C → K P →
      ∃ g, Computes (Base A) cut g ∧ ∀ {x y}, C x y → C (f x) (g y)

omit [Oracle A] in
theorem Arg.simple {f : OrdType hM → OrdType hM}
    (d : ∀ {B : SortContext sig} {x : Val M B → OrdType hM}, R x → R (fun v => f (x v)))
    (w : ∀ {P cut C}, Reflects (Base A) P cut C → Computes (Base A) cut f ∧
      ∀ {x y}, C x y → C (f x) (f y)) : Arg A f := by
  exact ⟨d,_,Can.paired hM,fun e _ => ⟨_,w e⟩⟩

theorem Arg.input (A : Rel hM) [Oracle A] : Arg A (fun x => x) :=
  simple (fun a => a) (fun _ => ⟨⟨On.id (prim A),fun l => l⟩,fun s => s⟩)

theorem Arg.const (A : Rel hM) [Oracle A] (c : OrdType hM) : Arg A (fun _ => c) := by
  refine ⟨fun _ => (O.const c).graph,_,Can.const c,?_⟩
  intro P cut C h m
  obtain ⟨t,u⟩ := h.forward m
  exact ⟨fun _ => t,⟨On.const (prim A) t,fun _ => h.tgt u⟩,fun _ => u⟩

theorem Arg.fst (a : Arg A f) : Arg A (fun x => OP.fst (f x)) := by
  obtain ⟨K,g,e⟩ := a.code
  refine ⟨fun {_ x} t => R.fst (i := fun v => f (x v)) (a.defined (x := x) t),_,g,?_⟩
  intro P cut C h m
  obtain ⟨f',r,w⟩ := e h m
  have c : Computes (Base A) cut OP.fst :=
    ⟨On.left (prim A),fun l => l.left (parts _).left⟩
  exact ⟨_,r.follow c (defs A),fun s => h.left (w s)⟩

theorem Arg.snd (a : Arg A f) : Arg A (fun x => OP.snd (f x)) := by
  obtain ⟨K,g,e⟩ := a.code
  refine ⟨fun {_ x} t => R.snd (i := fun v => f (x v)) (a.defined (x := x) t),_,g,?_⟩
  intro P cut C h m
  obtain ⟨f',r,w⟩ := e h m
  have c : Computes (Base A) cut OP.snd :=
    ⟨On.right (prim A),fun l => l.left (parts _).right⟩
  exact ⟨_,r.follow c (defs A),fun s => h.right (w s)⟩

theorem Arg.pack (a : Arg A f) (b : Arg A g) : Arg A (fun x => OP.pack (f x) (g x)) := by
  obtain ⟨K,u,e⟩ := a.code
  obtain ⟨L,v,d⟩ := b.code
  refine ⟨fun {_ x} r => R.pack (i := fun v => f (x v)) (j := fun v => g (x v))
    (a.defined (x := x) r) (b.defined (x := x) r),_,u.and v,?_⟩
  rintro P cut C h ⟨m,n⟩
  obtain ⟨f',r,w⟩ := e h m
  obtain ⟨g',s,t⟩ := d h n
  exact ⟨_,r.tuple s (fun i j => h.xpair i j),fun k => h.mkPair (w k) (t k)⟩

end Machine

#print axioms Machine.Arg.pack

end IHMS2.Internal.Chart
