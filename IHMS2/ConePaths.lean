import IHMS2.LayerInduction

/- Build the actual two-coordinate observations from lists of point
addresses. No finiteness assumption on tags or on the ambient word type. -/
namespace IHMS2.Route
universe u v w t

variable {X : Type u} {D : Type v} {P : Type w} {C : Type t}

noncomputable def minimum (L : Scale D) (f : P → D) (endVal : D) :
    List P → D
  | [] => endVal
  | x::xs => L.meet (f x) (minimum L f endVal xs)

theorem minEnd (L : Scale D) (f : P → D) (d : D) (l : List P) :
    L.le (minimum L f d l) d := by
  induction l with
  | nil => exact L.refl _
  | cons _ _ ih => exact L.trans (L.lo _ _).2 ih

theorem minMem (L : Scale D) (f : P → D) (d : D) (l : List P)
    (p) (e : p ∈ l) : L.le (minimum L f d l) (f p) := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp e with rfl|m
    · exact (L.lo _ _).1
    exact L.trans (L.lo _ _).2 (ih m)

theorem minIn (L : Scale D) (f : P → D) (d : D) (l : List P) :
    minimum L f d l = d ∨ ∃ p ∈ l, minimum L f d l = f p := by
  induction l with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    rw [minimum,Scale.meet]
    split
    · exact Or.inr ⟨x,List.mem_cons_self,rfl⟩
    rcases ih with eq|⟨p,e,q⟩
    · exact Or.inl eq
    exact Or.inr ⟨p,List.mem_cons_of_mem _ e,q⟩

theorem mapMin (L : Scale D) (anti : ∀ ⦃a b⦄, L.le a b → L.le b a → a = b)
    {ρ : D → D} (mono : L.Restore ρ) (a b : D) :
    L.meet (ρ a) (ρ b) = ρ (L.meet a b) := by
  unfold Scale.meet
  split <;> split
  · rfl
  · rename_i l ab
    exact anti l (mono.mono ((L.total _ _).resolve_left ab))
  · rename_i l ab
    exact False.elim (l (mono.mono ab))
  rfl

theorem pathMap (L : Scale D) (anti : ∀ ⦃a b⦄, L.le a b → L.le b a → a = b)
    {ρ : D → D} (mono : L.Restore ρ)
    {f g : P → D} {d e : D} (last : d = ρ e) {l : List P}
    (h : ∀ p ∈ l, f p = ρ (g p)) :
    minimum L f d l = ρ (minimum L g e l) := by
  induction l with
  | nil => exact last
  | cons x xs ih =>
    rw [minimum,minimum,h x List.mem_cons_self,
      ih (fun p e => h _ (List.mem_cons_of_mem _ e)),mapMin L anti mono]

#print axioms pathMap

/-- Addresses of all proper observations. The list before p omits
both the root and p. Only the paths of listed points are used. -/
structure Paths (X : Type u) (D : Type v) (P : Type w) where
  L : Scale D
  anti : ∀ ⦃a b⦄, L.le a b → L.le b a → a = b
  value : X → D
  word : X → P → D
  pts : X → List P
  prev : X → P → List P
  prior : ∀ x q, q ∈ pts x → ∀ p ∈ prev x q, p ∈ pts x
  branch : ∀ x q, q ∈ pts x → ∀ p ps, prev x q = p::ps → prev x p = []
  mass : X → Nat
  step : X → X → Prop
  decr : ∀ ⦃x y⦄, step x y → mass y < mass x
  ne : ∀ ⦃x y⦄, step x y → value x ≠ value y

namespace Paths

variable (T : Paths X D P)

def Entry (x : X) (p : P) := p ∈ T.pts x ∧ T.prev x p = []

noncomputable def pair (x : X) (q : P) :=
  (T.L.meet (T.value x) (minimum T.L (T.word x) (T.word x q) (T.prev x q)),T.word x q)

noncomputable def obs : Observations X D where
  L := T.L
  value := T.value
  points x := (T.pts x).map (T.pair x)
  mass := T.mass
  step := T.step
  decr := T.decr
  ne := fun _ _ e a b => T.ne e (T.anti a b)
  cap := by
    intro x a e
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp e
    exact (T.L.lo _ _).1

/-- One observed branch and all its proper observations after re-rooting.
The last two fields express inclusion both ways, with no order assumption
on the list in which observations are enumerated. -/
structure Branch (x y : X) (p : P) (ρ : D → D) : Prop where
  good : T.L.Restore ρ
  entry : T.Entry x p
  root : T.word x p = ρ (T.value y)
  mapped : ∀ q, q ∈ T.pts y → T.word x q = ρ (T.word y q)
  sub : ∀ q, q ∈ T.pts y → q ∈ T.pts x ∧ T.prev x q = p :: T.prev y q
  back : ∀ q, q ∈ T.pts x → ∀ l, T.prev x q = p::l → q ∈ T.pts y

variable {T} {x y : X} {p : P} {ρ : D → D}

theorem Branch.first (b : T.Branch x y p ρ) :
    T.pair x p = T.L.carry (T.value x) ρ (T.obs.token y) := by
  simp only [pair,b.entry.2,minimum,b.root,Observations.token,obs,Scale.carry]

theorem Branch.more (b : T.Branch x y p ρ) {q} (m : q ∈ T.pts y) :
    T.pair x q = T.L.carry (T.value x) ρ (T.pair y q) := by
  have w := b.mapped q m
  have e := pathMap T.L T.anti b.good (f:=T.word x) (g:=T.word y) w
    (fun u t => b.mapped u (T.prior y q m u t))
  unfold pair Scale.carry
  dsimp only
  rw [(b.sub q m).2,minimum,e,b.root,w,mapMin T.L T.anti b.good]

theorem Branch.lift (b : T.Branch x y p ρ) : T.obs.Lifts x y ρ := by
  intro a e
  rcases e with rfl|e
  · exact List.mem_map.mpr ⟨_,b.entry.1,b.first⟩
  obtain ⟨q,m,rfl⟩ := List.mem_map.mp e
  exact List.mem_map.mpr ⟨_,(b.sub q m).1,b.more m⟩

/-- A representative can be chosen independently for every address.
The restoration map must be common to the entire countable test. -/
def Common (T : Paths X D P) := ∀ f : Nat → X,
  ∃ ρ, T.L.Restore ρ ∧ ∀ i p, T.Entry (f i) p →
    ∃ y, T.step (f i) y ∧ T.Branch (f i) y p ρ

theorem coverOne {x : X}
    (h : ∀ p, T.Entry x p → ∃ y, T.step x y ∧ T.Branch x y p ρ) :
    ∃ ks : List X, (∀ y, y ∈ ks → T.step x y ∧ T.obs.Lifts x y ρ) ∧
      ∀ a, a ∈ T.obs.points x → ∃ y, y ∈ ks ∧ ∃ b, T.obs.All y b ∧
        a = T.L.carry (T.value x) ρ b := by
  classical
  let pick (p : P) := if e : T.Entry x p then (h p e).choose else x
  let ps := (T.pts x).filter (fun p => decide (T.prev x p = []))
  have inc (p) : p ∈ ps ↔ T.Entry x p := by
    simp [ps,Entry]
  have link (p) (e : T.Entry x p) : T.step x (pick p) ∧ T.Branch x (pick p) p ρ := by
    simp only [pick,dif_pos e]
    exact (h p e).choose_spec
  refine ⟨ps.map pick,?_,?_⟩
  · intro y e
    obtain ⟨p,m,rfl⟩ := List.mem_map.mp e
    obtain ⟨s,b⟩ := link p ((inc p).mp m)
    exact ⟨s,b.lift⟩
  intro a e
  obtain ⟨q,m,rfl⟩ := List.mem_map.mp e
  cases eq : T.prev x q with
  | nil =>
    have entry : T.Entry x q := ⟨m,eq⟩
    exact ⟨pick q,List.mem_map.mpr ⟨q,(inc q).mpr entry,rfl⟩,_,
      Or.inl rfl,(link q entry).2.first⟩
  | cons p ps' =>
    have entry : T.Entry x p := ⟨T.prior x q m p (by rw [eq]; exact List.mem_cons_self),
      T.branch x q m p ps' eq⟩
    have b := (link p entry).2
    have u := b.back q m _ eq
    exact ⟨pick p,List.mem_map.mpr ⟨p,(inc p).mpr entry,rfl⟩,T.pair (pick p) q,
      Or.inr (List.mem_map.mpr ⟨_,u,rfl⟩),b.more u⟩

theorem covers (common : T.Common) : T.obs.Covers := by
  intro f
  obtain ⟨r,g,h⟩ := common f
  let ks (i) := (coverOne (h i)).choose
  have e i := (coverOne (h i)).choose_spec
  exact ⟨r,ks,g,fun i => (e i).1,fun i => (e i).2⟩

#print axioms covers

/-- Full values are compared in the untruncated cone order.
The reference item z is always in positive form. -/
structure Cones (T : Paths X D P) (C : Type t) where
  order : Scale C
  base : X → C
  full : X → P → C
  separates : ∀ x q, q ∈ T.pts x → ∀ z,
    (T.L.le (T.value z) (T.word x q) ↔ order.le (base z) (full x q)) ∧
    (T.L.le (T.word x q) (T.value z) ↔ order.le (full x q) (base z))

namespace Cones

variable (F : Cones T C)

def Range := ∀ x p q ps, q ∈ T.pts x → T.prev x q = p::ps →
  ¬ F.order.le (F.full x p) (F.base x) →
  (∀ v ∈ T.prev x q, F.order.le (F.base x) (F.full x v)) →
  F.order.le (F.base x) (F.full x q) →
  ¬ F.order.le (F.full x p) (F.full x q)

def Steps := ∀ x y, T.step x y → ∃ p ρ, T.Branch x y p ρ ∧
  ∀ q, q ∈ T.pts y → (F.order.le (F.base y) (F.full y q) ↔
    F.order.le (F.full x p) (F.full x q))

theorem links (steps : F.Steps) : T.obs.Links := by
  intro x y e
  obtain ⟨_,_,b,_⟩ := steps x y e
  exact ⟨_,b.good,b.lift⟩

theorem rangeBound (steps : F.Steps) (r : F.Range) : T.obs.RangeBound := by
  intro x y s up a e min hi
  obtain ⟨q,m,rfl⟩ := List.mem_map.mp e
  obtain ⟨p,ρ,b,sign⟩ := steps x y s
  obtain ⟨mq,prev⟩ := b.sub q m
  have root : T.L.le (T.value y) (T.word x p) := b.root ▸ b.good.up _
  have larger : ¬ F.order.le (F.full x p) (F.base x) := by
    intro ge
    exact up (T.L.trans root ((F.separates x p b.entry.1 x).2.mpr ge))
  have qmin : T.L.le (T.value x) (minimum T.L (T.word y) (T.word y q) (T.prev y q)) :=
    T.L.trans min (T.L.lo _ _).2
  have transfer (v) (mv : v ∈ T.pts y) (lo : T.L.le (T.value x) (T.word y v)) :
      F.order.le (F.base x) (F.full x v) := by
    apply (F.separates x v (b.sub v mv).1 x).1.mp
    rw [b.mapped v mv]
    exact T.L.trans lo (b.good.up _)
  apply r x p q _ mq prev larger
  · rw [prev]
    intro v l
    rcases List.mem_cons.mp l with rfl|m'
    · exact (F.order.total _ _).resolve_right larger
    exact transfer v (T.prior y q m v m') (T.L.trans qmin (minMem _ _ _ _ _ m'))
  · exact transfer q m (T.L.trans qmin (minEnd _ _ _ _))
  exact (sign q m).mp ((F.separates y q m y).1.mp hi)

#print axioms rangeBound

end Cones

structure Size (T : Paths X D P) where
  pool : Nat → D → Prop
  root : ∀ x n, T.mass x ≤ n → pool n (T.value x)
  cone : ∀ x n, T.mass x ≤ n → ∀ p ∈ T.pts x, pool n (T.word x p)
  well : ∀ n, Well T.L.le (pool n)

theorem Size.bounded (sz : T.Size) : T.obs.Bounded := by
  intro n f test
  apply sz.well n f
  intro i
  obtain ⟨x,m,e⟩ := test i
  rcases e with p|⟨q,mq,memb⟩
  · rw [p]; exact sz.root x n m
  obtain ⟨p,mp,rfl⟩ := List.mem_map.mp mq
  rcases memb with p1|p2
  · rw [p1]
    unfold pair
    dsimp only
    rw [Scale.meet]
    split
    · exact sz.root x n m
    rcases minIn T.L (T.word x) (T.word x p) (T.prev x p) with d|⟨v,j,h⟩
    · rw [d]; exact sz.cone x n m p mp
    rw [h]; exact sz.cone x n m _ (T.prior x p mp v j)
  rw [p2]; exact sz.cone x n m p mp

theorem sameLabel (F : T.Cones C) (sz : T.Size) (steps : F.Steps)
    (common : T.Common) (r : F.Range) (recov : T.obs.Recovery) :
    ∀ f, ¬ Seq.Thin T.obs.V f :=
  T.obs.sameLabel sz.bounded (F.links steps) (F.rangeBound steps r)
    (covers common) recov

#print axioms sameLabel

end Paths
end IHMS2.Route
