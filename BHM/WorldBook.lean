import BHM.WorldLink

namespace IHMS2.Real
open Supply Marked Copies Link Cell

noncomputable def zeroRank : Rank := Classical.choose first
noncomputable def emptyStamp : Stamp := (zeroRank,fun _ => 0)

noncomputable def cellKey : Cell → Nat × Stamp × Nat
  | tag s n => (0,s,n)
  | star n => (1,emptyStamp,n)
  | num n => (2,emptyStamp,n)

noncomputable def siteKey (P : Site) : Page × Bytes :=
  (((P.E.m,P.E.n,P.a),fun j x => cellKey (P.T j x),P.r),P.E.len)

theorem siteFaithful : Injective siteKey := by
  rintro ⟨⟨m,n,l⟩,T,a,r⟩ ⟨⟨m',n',l'⟩,U,b,w⟩ e
  simp only [siteKey,Prod.mk.injEq] at e
  obtain ⟨⟨⟨rfl,rfl,rfl⟩,p,rfl⟩,rfl⟩ := e
  have g : T = U := by
    funext j x
    have d : cellKey (T j x) = cellKey (U j x) := congrFun (congrFun p j) x
    revert d;cases T j x <;> cases U j x <;> simp [cellKey]
  rw [g]

noncomputable def registry := (pages.prod Encoding.bytes).narrow siteFaithful

noncomputable def dummy : Site :=
  ⟨⟨0,0,fun _ => 0⟩,fun _ _ => num 0,zeroRank,0⟩

def orderSite (P Q : Site) := side.le (value P) (value Q)

/-- The finite chart supplies geometry only. The exit payment is
defined separately on the unbounded alphabet. -/
def geometryOnly : Registry where
  admissible := fun _ _ _ => False
  menu := fun _ _ _ _ => True

def Geometry (h : Nat) (P : Site) := Ev fun u =>
  Stage geometryOnly P.E (paint P.T u) (floor u P.a) h P.r ∧
    Shape P.E (paint P.T u) P.r

def Group := Site → Prop

def AnyImage (h : Nat) (S : Group) (P Q : Site) :=
  S Q ∧ ∃ a, Project h a P Q

noncomputable def account (h : Nat) (S : Group) :=
  menu registry dummy orderSite (AnyImage h S)

def Paid (h : Nat) (S : Group) (P : Site) :=
  ∀ ⦃x s n⦄, P.exit h x → P.T h x = tag s n →
    ∀ Q, AnyImage h S ((P.atPos x).bare h) Q → account h S s Q

def Level (h : Nat) (P : Site) : Prop :=
  Geometry h P ∧ ∀ i, 0 < i → i < h → Paid i (Level i) P
termination_by h

def Draw (h : Nat) := AnyImage h (Level h)
noncomputable def book (h : Nat) := account h (Level h)

variable {h i x w k : Nat} {P Q : Site} {s : Stamp} {a : Rank}

theorem bookWell (h s) : Well orderSite (book h s) := menuWell _ _ _ _ _

theorem newBook (h : Nat) (f : Nat → Site) (a : Nat → Rank)
    (w : Well orderSite (Images (Draw h) f)) :
    ∃ s : Stamp, (∀ i, before (a i) s.1) ∧ book h s = Images (Draw h) f :=
  menuSupply registry dummy orderSite (Draw h) f a w

theorem levelRule : Level h P ↔ Geometry h P ∧ ∀ i, 0 < i → i < h → Paid i (Level i) P := by
  rw [Level]

theorem Level.geo (f : Level h P) : Geometry h P := (levelRule.mp f).1

theorem Level.paid (f : Level h P) (p : 0 < i) (l : i < h) :
    Paid i (Level i) P := (levelRule.mp f).2 i p l

theorem Geometry.first (g : Geometry h P) :
    0 < h ∧ h ≤ P.E.m ∧ P.on h P.r := by
  obtain ⟨u,q,_⟩ := g.get
  exact ⟨q.low,q.high,(paintOn _ _ _ _).mp q.active⟩

theorem Level.small (f : Level h P) (p : 0 < i) (l : i ≤ h) : Level i P := by
  apply levelRule.mpr
  exact ⟨f.geo.mono fun _ e => ⟨e.1.small p l,e.2⟩,fun _ v d => f.paid v (Nat.lt_of_lt_of_le d l)⟩

theorem Geometry.normal (g : Geometry h P) : normal (value P) := by
  obtain ⟨u,⟨q,_⟩,e,d⟩ :=
    (g.both ((reading (short (value P)) (value P)).both (mapShort (value P)))).get
  apply e.2.mp;rw [d,paintValue,rawClip (bodyRaw q.origin)]

theorem Geometry.note (g : Geometry h P) : (Real.note P.E P.T h P.r).val = value P := by
  obtain ⟨u,⟨q,_⟩,e,d⟩ := (g.both ((reading (Real.note P.E P.T h P.r).val (value P)).both
    (paintNote P.E P.T h P.r))).get
  apply e.2.mp;rw [d,paintValue,q.positive.shortEq (Nat.lt_of_lt_of_le q.low q.high) q.origin]

#print axioms Level
#print axioms newBook
#print axioms Geometry.note

def New (h : Nat) (P : Site) (x : Nat) := P.exit h x ∧
  ∃ n, P.T h x = num n ∧ n ≤ number (P.T h P.r)

def Family (h : Nat) (P Q : Site) := ∃ x, New h P x ∧ Draw h (P.atPos x) Q

def Payment (h : Nat) (P : Site) (s : Stamp) :=
  ∀ ⦃Q⦄, Family h P Q → book h s Q

theorem noDummy {Q} : ¬Draw h dummy Q := by
  rintro ⟨_,a,p⟩
  exact Nat.lt_irrefl 0 p.active.2.2

theorem encodeFamily (h : Nat) (f : Nat → Site) :
    ∃ g, Images (Draw h) g = Images (Family h) f := by
  classical
  let g := fun n =>
    if New h (f (unpair n).1) (unpair n).2 then
      (f (unpair n).1).atPos (unpair n).2 else dummy
  refine ⟨g,?_⟩
  funext y;apply propext
  constructor
  · rintro ⟨n,a⟩
    unfold g at a
    split at a
    next d => exact ⟨_,_,d,a⟩
    exact False.elim (noDummy a)
  rintro ⟨i,x,d,r⟩
  exact ⟨pair i x,by simpa [g,unpairPair,d] using r⟩

theorem collective {f : Nat → Site} (w : Well orderSite (Images (Family h) f)) :
    ∃ s : Stamp, ∀ i, before (f i).a s.1 ∧ Payment h (f i) s := by
  obtain ⟨g,e⟩ := encodeFamily h f
  obtain ⟨s,p,m⟩ := newBook h g (fun i => (f i).a) (e.symm ▸ w)
  refine ⟨s,fun i => ⟨p i,?_⟩⟩
  intro Q k
  rw [m,e];exact ⟨i,k⟩

theorem wellBound {A : Group} {n : Nat} (q : ∀ P, A P → (value P).length ≤ n) :
    Well orderSite A := by
  intro f m
  exact small n (fun i => value (f i)) (fun _ => q _ (m _))

theorem fixedWell (h : Nat) (P : Site) : Well orderSite (Draw h P) := by
  apply wellBound (n:=P.E.len P.r * P.E.m)
  rintro Q ⟨_,a,p⟩
  rw [valueSize,p.layout,p.root];exact Nat.le_refl _

theorem lowerSize (p : Geometry h P) (mem : P.on h x) (d : P.r < x) :
    P.E.len x < P.E.len P.r := by
  obtain ⟨u,f,t⟩ := p.get
  exact t.less ((paintOn _ u _ _).mpr (mem.lower f.low)) d

theorem single (g : Geometry h P) :
    ∃ s : Stamp, before P.a s.1 ∧ Payment h P s := by
  have w : Well orderSite (Images (Family h) (fun _ => P)) := by
    apply wellBound (n:=P.E.len P.r * P.E.m)
    rintro Q ⟨_,x,⟨e,_⟩,_,a,p⟩
    have l := lowerSize g (e.on g.first.2.2) e.1
    rw [valueSize,p.layout,p.root]
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt l)
  obtain ⟨s,p⟩ := collective w
  exact ⟨s,p 0⟩

#print axioms fixedWell
#print axioms collective
#print axioms single
end IHMS2.Real
