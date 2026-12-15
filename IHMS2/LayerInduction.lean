import IHMS2.ObservationGap

/- Order-theoretic layer induction. A layer is a set of trees with its
observation rule. The geometric hypotheses appear in Up and Down below. -/
namespace IHMS2

universe u v w

def Well {X : Type u} (V : X → X → Prop) (A : X → Prop) :=
  ∀ f, (∀ i, A (f i)) → ¬ Seq.Thin V f

def Images {X : Type u} (R : X → X → Prop) (f : Nat → X) (x : X) :=
  ∃ i, R (f i) x

namespace Well

variable {X : Type u} {V : X → X → Prop} {A B : X → Prop}

theorem mono (h : Well V A) (s : ∀ x, B x → A x) : Well V B :=
  fun f m => h f (fun i => s _ (m i))

theorem change {W : X → X → Prop} (h : Well V A)
    (vw : ∀ x y, V x y → W x y) : Well W A :=
  fun f m bad => h f m (fun _ _ lt e => bad _ _ lt (vw _ _ e))

theorem union (a : Well V A) (b : Well V B) : Well V (fun x => A x ∨ B x) := by
  intro f m bad
  obtain ⟨k,ik,all⟩ := Seq.split (fun i => A (f i))
  have d : Seq.Thin V (fun i => f (k i)) := fun i j lt => bad _ _ (ik i j lt)
  rcases all with l|r
  · exact a _ l d
  exact b _ (fun i => (m _).resolve_left (r i)) d

end Well

/-- For a strict descent, the label either stays put or strictly decreases. -/
structure Coloring {X : Type u} (V : X → X → Prop) (K : Type w) where
  tag : X → K
  lt : K → K → Prop
  wf : WellFounded lt
  desc : ∀ ⦃x y⦄, ¬ V x y → tag x = tag y ∨ lt (tag y) (tag x)

namespace Coloring

variable {X : Type u} {K : Type w} {V : X → X → Prop} (C : Coloring V K)

def slice (A : X → Prop) (k : K) (x : X) := A x ∧ C.tag x = k
def lower (A : X → Prop) (k : K) (x : X) := A x ∧ C.lt (C.tag x) k

theorem merge {A : X → Prop} (parts : ∀ k, Well V (C.slice A k)) : Well V A := by
  intro f m bad
  have localGood (k) : ∀ n, C.tag (f n) = k → False := by
    induction k using C.wf.induction with
    | h k ih =>
      intro n eq
      have e (i) : C.tag (f (n+i)) = k := by
        cases i with
        | zero => exact eq
        | succ i =>
          rcases C.desc (bad n (n+(i+1)) (by omega)) with l|l
          · exact l.symm.trans eq
          rw [eq] at l
          exact False.elim (ih _ l _ rfl)
      exact parts k (fun i => f (n+i)) (fun i => ⟨m _,e i⟩)
        (fun _ _ l => bad _ _ (Nat.add_lt_add_left l n))
  exact localGood _ 0 rfl

theorem lowerGood {A : X → Prop} {k}
    (ind : ∀ j, C.lt j k → Well V (C.slice A j)) : Well V (C.lower A k) := by
  apply C.merge
  intro j f m
  have l := (m 0).1.2
  rw [(m 0).2] at l
  exact ind j l f (fun i => ⟨(m i).1.1,(m i).2⟩)

end Coloring

namespace Observations

variable {X : Type u} {D : Type v} {K : Type w} (O : Observations X D)

def restrict (A : X → Prop) : Observations (Subtype A) D where
  L := O.L
  value := fun x => O.value x.val
  points := fun x => O.points x.val
  mass := fun x => O.mass x.val
  step := fun x y => O.step x.val y.val
  decr := fun _ _ h => O.decr h
  ne := fun _ _ h => O.ne h
  cap := fun _ _ h => O.cap h

structure Facts (A : X → Prop) : Prop where
  bounded : (O.restrict A).Bounded
  links : (O.restrict A).Links
  range : (O.restrict A).RangeBound
  covers : (O.restrict A).Covers
  closed : ∀ ⦃x y⦄, A x → O.step x y → A y

theorem localRecovery {A} (facts : O.Facts A)
    (test : ∀ f, (∀ i, A (f i)) → Well O.V (Images O.step f) → ¬ Seq.Thin O.V f) :
    Well O.V A := by
  let H := O.restrict A
  have r : H.Recovery := by
    intro f well
    apply test (fun i => (f i).val) (fun i => (f i).property)
    intro g m bad
    have inside (i) : A (g i) := by
      obtain ⟨j,h⟩ := m i
      exact facts.closed (f j).property h
    let s := fun i => (⟨g i,inside i⟩ : Subtype A)
    apply well s _ bad
    intro j
    obtain ⟨i,h⟩ := m j
    exact ⟨i,h⟩
  intro f m
  exact H.sameLabel facts.bounded facts.links facts.range facts.covers r
    (fun i => ⟨f i,m i⟩)

#print axioms localRecovery

/-- The high family consists of projections at a fixed positive height.
Use complete labels so that the order comparison applies on the whole space.
Exits of strictly smaller height have to use the outside family or a paid
smaller label. Old marked exits are included in the promotion hypothesis. -/
structure High {Y : Type u} (C : Coloring O.V K) (A paid : X → Prop)
    (exit : X → X → Prop) (V' : Y → Y → Prop) (dest : Y → Prop) : Prop where
  facts : ∀ k, O.Facts (C.slice A k)
  exits : ∀ k x z, C.slice A k x → exit x z →
    O.step x z ∨ C.lower A k z ∨ paid z
  promote : ∀ k f, (∀ i, C.slice A k (f i)) → Well O.V (Images exit f) →
    ∃ g : Nat → Y, (∀ i, dest (g i)) ∧ ∀ i j, V' (g i) (g j) → O.V (f i) (f j)

theorem highRecovery {Y : Type u} {C : Coloring O.V K} {A paid exit}
    {V' : Y → Y → Prop} {dest}
    (high : O.High C A paid exit V' dest)
    (outside : Well O.V paid) (above : Well V' dest) : Well O.V A := by
  apply C.merge
  intro k
  induction k using C.wf.induction with
  | h k ih =>
    apply O.localRecovery (high.facts k)
    intro f mem well bad
    have ex : Well O.V (Images exit f) := by
      apply (well.union ((C.lowerGood ih).union outside)).mono
      rintro z ⟨i,l⟩
      exact (high.exits k _ _ (mem i) l).imp_left (fun h => ⟨i,h⟩)
    obtain ⟨g,m,refl⟩ := high.promote k f mem ex
    exact above g m (fun i j lt h => bad _ _ lt (refl _ _ h))

end Observations

structure Layer (X : Type u) (D : Type v) (K : Type w) where
  obs : Observations X D
  colors : Coloring obs.V K
  domain : X → Prop
  actual : X → Prop
  inside : ∀ ⦃x⦄, actual x → domain x
  child : X → X → Prop
  exit : X → X → Prop

namespace Layer

variable {X : Type u} {D : Type v} {K : Type w} (A B : Layer X D K)

/-- The complete recovery assertion for a single layer. -/
def Recover := ∀ f : Nat → X, (∀ i, A.domain (f i)) →
  Well A.obs.V (Images A.child f) → ¬ Seq.Thin A.obs.V f

def Sound := Well A.obs.V A.actual

/-- A comprises the lower layer. The only assumption concerning the
direct children in B is local to the family being tested. -/
structure Up : Prop where
  domain : ∀ x, B.domain x → A.domain x
  order : ∀ x y, A.obs.V x y → B.obs.V x y
  branches : ∀ f, (∀ i, B.domain (f i)) →
    ∃ H M, A.obs.High A.colors H (fun _ => False) A.exit B.obs.V (Images B.child f) ∧
      Well A.obs.V M ∧ (∀ x, Images A.child f x → H x ∨ M x)

theorem up (transport : A.Up B) (prior : A.Recover) : B.Recover := by
  intro f m child
  obtain ⟨H,M,high,marked,cover⟩ := transport.branches f m
  have one : Well A.obs.V H := A.obs.highRecovery high
    (fun _ h => False.elim (h 0)) child
  intro bad
  exact prior f (fun i => transport.domain _ (m i)) ((one.union marked).mono cover)
    (fun _ _ lt v => bad _ _ lt (transport.order _ _ v))

/-- Here the high family is formed from a test family with fixed root label.
Its projections with lower exit height may use the original observation
images or the smaller original labels. -/
structure Down : Prop where
  facts : ∀ k, A.obs.Facts (A.colors.slice A.actual k)
  branches : ∀ k f, (∀ i, A.colors.slice A.actual k (f i)) →
    ∃ H, A.obs.High A.colors H
      (fun x => Images A.obs.step f x ∨ A.colors.lower A.actual k x)
      A.exit B.obs.V B.actual ∧
      (∀ x, Images A.child f x →
        H x ∨ Images A.obs.step f x ∨ A.colors.lower A.actual k x)

theorem down (transport : A.Down B) (recover : A.Recover) (above : B.Sound) :
    A.Sound := by
  apply A.colors.merge
  intro k
  induction k using A.colors.wf.induction with
  | h k ih =>
    apply A.obs.localRecovery (transport.facts k)
    intro f m same
    obtain ⟨H,high,cover⟩ := transport.branches k f m
    have paid := same.union (A.colors.lowerGood ih)
    have one := A.obs.highRecovery high paid above
    exact recover f (fun i => A.inside (m i).1) ((one.union paid).mono cover)

#print axioms up
#print axioms down

def Starts (x : X) := ∃ f, f 0 = x ∧ (∀ i, A.actual (f i)) ∧ Seq.Thin A.obs.V f

structure Top : Prop where
  closed : ∀ ⦃x y⦄, A.actual x → A.child x y → A.actual y
  below : ∀ ⦃x y⦄, A.actual x → A.child x y → ¬ A.obs.V x y
  smaller : ∀ ⦃x y⦄, A.actual x → A.child x y → A.obs.mass y < A.obs.mass x

theorem startMem {x} (h : A.Starts x) : A.actual x := by
  obtain ⟨f,rfl,m,_⟩ := h
  exact m _

theorem descTrans {x y z} (xy : ¬ A.obs.V x y) (yz : ¬ A.obs.V y z) :
    ¬ A.obs.V x z :=
  fun xz => xy (A.obs.L.trans xz ((A.obs.L.total _ _).resolve_left yz))

theorem smallerStart {x} (h : A.Starts x) : ∃ y, A.Starts y ∧ ¬ A.obs.V x y := by
  obtain ⟨f,rfl,m,b⟩ := h
  exact ⟨f 1,⟨fun i => f (i+1),rfl,fun _ => m _,
    fun _ _ l => b _ _ (Nat.succ_lt_succ l)⟩,b 0 1 (by omega)⟩

def Reduced (x : X) := A.Starts x ∧ ∀ y, A.child x y → ¬ A.Starts y

theorem nextReduced (top : A.Top) (x) (h : A.Starts x) :
    ∃ y, A.Reduced y ∧ ¬ A.obs.V x y := by
  obtain ⟨y,s,v⟩ := A.smallerStart h
  let p := fun n => ∃ t, A.Starts t ∧ ¬ A.obs.V x t ∧ A.obs.mass t = n
  obtain ⟨n,⟨t,a,b,e⟩,mn⟩ := leastWitness (p:=p) ⟨_,y,s,v,rfl⟩
  refine ⟨t,⟨a,?_⟩,b⟩
  intro u child bad
  have m := A.startMem a
  have l := top.smaller m child
  rw [e] at l
  exact Nat.not_lt_of_le (mn _ ⟨u,bad,A.descTrans b (top.below m child),rfl⟩) l

theorem top (localTop : A.Top) (recover : A.Recover) : A.Sound := by
  intro f m b
  have start : A.Starts (f 0) := ⟨f,rfl,m,b⟩
  obtain ⟨x,hx,_⟩ := A.nextReduced localTop _ start
  let T := Subtype A.Reduced
  let ex := fun y : T => A.nextReduced localTop y.val y.property.1
  let next := fun y => (⟨(ex y).choose,(ex y).choose_spec.1⟩ : T)
  let t := fun n => Nat.rec (motive:=fun _ => T) ⟨x,hx⟩ (fun _ y => next y) n
  let g := fun i => (t i).val
  have lt (i) : ¬ A.obs.V (g i) (g (i+1)) := (ex (t i)).choose_spec.2
  have good : Well A.obs.V (Images A.child g) := by
    intro z hz bad
    have actual (i) : A.actual (z i) := by
      obtain ⟨j,c⟩ := hz i
      exact localTop.closed (A.startMem (t j).property.1) c
    obtain ⟨j,c⟩ := hz 0
    exact (t j).property.2 _ c ⟨z,rfl,actual,bad⟩
  apply recover g (fun i => A.inside (A.startMem (t i).property.1)) good
  intro i j l
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with eq|less
    · subst i; exact lt j
    exact A.descTrans (ih less) (lt j)

end Layer

/-- Index layers from zero, so the last layer of an m-row matrix is m-1. -/
theorem layerInduction {X : Type u} {D : Type v} {K : Type w}
    (layers : Nat → Layer X D K) (m : Nat)
    (base : (layers 0).Recover)
    (up : ∀ i, i < m → (layers i).Up (layers (i+1)))
    (down : ∀ i, i < m → (layers i).Down (layers (i+1)))
    (top : (layers m).Top) : (layers 0).Sound := by
  have recover (i) (le : i ≤ m) : (layers i).Recover := by
    induction i with
    | zero => exact base
    | succ i ih => exact Layer.up _ _ (up i le) (ih (by omega))
  have sound (n) (i) (eq : i+n = m) : (layers i).Sound := by
    induction n generalizing i with
    | zero =>
      have : i = m := by omega
      subst i; exact Layer.top _ top (recover _ (Nat.le_refl _))
    | succ n ih =>
      exact Layer.down _ _ (down i (by omega)) (recover i (by omega)) (ih (i+1) (by omega))
  exact sound m 0 (by omega)

#print axioms Layer.top
#print axioms layerInduction

namespace Seq

variable {X : Type u} (V : X → X → Prop)

def Indexed (l : List X) : List (Nat × X) :=
  List.ofFn fun i : Fin l.length => (i.val,l[i.val])

def Nonincreasing (l : List X) :=
  ∀ i j, i ≤ j → ∀ (hi : i < l.length) (hj : j < l.length), V l[j] l[i]

def WeakWord (l r : List X) :=
  ∀ i (hi : i < l.length), ∃ h : i < r.length, V l[i] r[i]

def Pair (a b : Nat × X) := a.1 ≤ b.1 ∧ V a.2 b.2

theorem indexedWitness {l : List X} {p} (m : p ∈ Indexed l) :
    ∃ i : Fin l.length, p = (i.val,l[i.val]) := by
  obtain ⟨i,h⟩ := List.mem_ofFn.mp m
  exact ⟨i,h.symm⟩

theorem wordFromDom (tr : ∀ ⦃a b c⦄, V a b → V b c → V a c) {l r : List X}
    (right : Nonincreasing V r) (dom : Dom (Pair V) (Indexed l) (Indexed r)) :
    WeakWord V l r := by
  intro i hi
  have m : (i,l[i]) ∈ Indexed l := List.mem_ofFn.mpr ⟨⟨i,hi⟩,rfl⟩
  obtain ⟨p,mp,v⟩ := dom _ m
  obtain ⟨j,rfl⟩ := indexedWitness mp
  have le : i ≤ j.val := v.1
  have lt := Nat.lt_of_le_of_lt le j.isLt
  exact ⟨lt,tr v.2 (right _ _ le lt j.isLt)⟩

theorem natThin (f : Nat → Nat) : ¬ Thin (· ≤ ·) f := by
  obtain ⟨n,⟨i,eq⟩,mn⟩ := leastWitness (p:=fun n => ∃ i, f i = n) ⟨_,0,rfl⟩
  intro b
  apply b i (i+1) (by omega)
  rw [eq]
  exact mn _ ⟨_,rfl⟩

theorem words (tr : ∀ ⦃a b c⦄, V a b → V b c → V a c)
    (f : Nat → List X) (sorted : ∀ i, Nonincreasing V (f i))
    (well : Well V (fun x => ∃ i, x ∈ f i)) : ¬ Thin (WeakWord V) f := by
  have h : ¬ Thin (Dom (Pair V)) (fun i => Indexed (f i)) := by
    apply noBadDom
    intro g m
    have r (a : Nat → Nat) (_ : Gap.Inc a) : ¬ Thin V (fun n => (g (a n)).2) := by
      apply well
      intro i
      obtain ⟨j,hj⟩ := m (a i)
      obtain ⟨b,eq⟩ := indexedWitness hj
      rw [eq]
      exact ⟨j,List.getElem_mem b.isLt⟩
    obtain ⟨i,j,lt,u,v⟩ := product (f:=fun n => (g n).1) (g:=fun n => (g n).2)
      (r:=(· ≤ ·)) (fun _ _ => natThin _) r
    exact fun b => b i j lt ⟨u,v⟩
  exact fun b => h (fun _ _ lt d => b _ _ lt (wordFromDom V tr (sorted _) d))

end Seq

namespace Layer
variable {X : Type u} {D : Type v} {K : Type w} (A : Layer X D K)

/-- At the bottom layer ordinary unaltered child trees are direct images. -/
structure Bottom : Prop where
  sorted : ∀ f : Nat → X, (∀ i, A.domain (f i)) →
    ∃ ks : Nat → List X, (∀ i, Seq.Nonincreasing A.obs.V (ks i)) ∧
      (∀ i y, y ∈ ks i → A.child (f i) y) ∧
      ∀ i j, A.colors.tag (f i) = A.colors.tag (f j) →
        Seq.WeakWord A.obs.V (ks i) (ks j) → A.obs.V (f i) (f j)

theorem bottom (b : A.Bottom) : A.Recover := by
  intro f m child bad
  obtain ⟨ks,sorted,mem,compare⟩ := b.sorted f m
  let P := fun i j => A.obs.V (f i) (f j)
  let C : Coloring P K :=
    ⟨fun i => A.colors.tag (f i),A.colors.lt,A.colors.wf,
      fun _ _ h => A.colors.desc h⟩
  have well : Well P (fun _ => True) := by
    apply C.merge
    intro k g fixed
    have w : Well A.obs.V (fun x => ∃ i, x ∈ ks (g i)) := by
      apply child.mono
      rintro x ⟨i,mi⟩
      exact ⟨_,mem _ _ mi⟩
    have tr : ∀ ⦃x y z⦄, A.obs.V x y → A.obs.V y z → A.obs.V x z :=
      fun _ _ _ a c => A.obs.L.trans a c
    intro thin
    apply Seq.words A.obs.V tr _ (fun i => sorted (g i)) w
    intro i j lt word
    exact thin i j lt (compare _ _ ((fixed i).2.trans (fixed j).2.symm) word)
  exact well (fun n => n) (fun _ => trivial) bad

end Layer

#print axioms Seq.words
#print axioms Layer.bottom

/-- A finite-height tower for a family of forests. The root order may
distinguish syntactic representatives only up to the value preorder. -/
structure Tower {T : Type u} (V : T → T → Prop) (family : T → Prop)
    (X : Type u) (D : Type v) (K : Type w) where
  levels : Nat → Layer X D K
  last : Nat
  bottom : (levels 0).Bottom
  up : ∀ i, i < last → (levels i).Up (levels (i+1))
  down : ∀ i, i < last → (levels i).Down (levels (i+1))
  top : (levels last).Top
  roots : T → List X
  actual : ∀ t, family t → ∀ x, x ∈ roots t → (levels 0).actual x
  sorted : ∀ t, family t → Seq.Nonincreasing (levels 0).obs.V (roots t)
  reflect : ∀ s t, family s → family t →
    Seq.WeakWord (levels 0).obs.V (roots s) (roots t) → V s t

theorem Tower.forest {T X : Type u} {D : Type v} {K : Type w}
    {V : T → T → Prop} {family} (t : Tower V family X D K) : Well V family := by
  intro f m b
  have trees := layerInduction t.levels t.last (Layer.bottom _ t.bottom) t.up t.down t.top
  let O := (t.levels 0).obs
  have tr : ∀ ⦃x y z⦄, O.V x y → O.V y z → O.V x z :=
    fun _ _ _ a c => O.L.trans a c
  have a : Well O.V (fun x => ∃ i, x ∈ t.roots (f i)) := by
    apply Well.mono trees
    rintro x ⟨i,mi⟩
    exact t.actual _ (m i) _ mi
  apply Seq.words O.V tr _ (fun i => t.sorted _ (m i)) a
  exact fun i j l w => b i j l (t.reflect _ _ (m i) (m j) w)

/-- It suffices that all terms smaller than a given term fit into the
same finite-row family as that term. -/
theorem unbounded {T X : Type u} {D : Type v} {K : Type w}
    (V : T → T → Prop) (height : T → Nat)
    (bound : ∀ s t, ¬ V s t → height t ≤ height s)
    (towers : ∀ n, Tower V (fun t => height t ≤ n) X D K)
    (f : Nat → T) : ¬ Seq.Thin V f := by
  intro b
  apply (towers (height (f 0))).forest f _ b
  intro i
  cases i with
  | zero => exact Nat.le_refl _
  | succ i => exact bound _ _ (b 0 _ (Nat.zero_lt_succ _))

#print axioms Tower.forest
#print axioms unbounded

end IHMS2
