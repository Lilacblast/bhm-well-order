import BHM.ExitLabel

namespace IHMS2.Real
open Supply Marked Copies Link Cell

variable {P Q R : Site} {T : Canvas} {x y z w h i k j m n : Nat} {a b : Rank} {A : Group}

def One (h : Nat) (P : Site) (x : Nat) :=
  P.on (h+1) x ∧ P.r < x ∧ cols P.T h x = cols P.T h P.r + 1

theorem One.edge (v : One h P x) : Edge (cols P.T) (h+1) P.r x := by
  refine ⟨v.1.2.1,v.2.1,?_⟩
  rintro z ⟨g,t⟩ l
  rcases Nat.eq_or_lt_of_le t with e|e
  · exact e.symm
  have lower := insideRank v.1.2.1 (priorRows g (Nat.le_succ h)) e
  have higher := insideRank g (memLast _ _ _) l
  have eq := v.2.2
  omega

theorem One.afterPoint (v : One h P x) (p : Point h (P.atPos x) y) : One h P y :=
  ⟨v.1.bandAfter v.2.1 p.band,Nat.lt_trans v.2.1 p.1,p.2.2.1.2.1.symm.trans v.2.2⟩

theorem One.pull (v : One h P x) (p : (P.atPos x).exit h y) : P.exit h y :=
  ⟨Nat.lt_trans v.2.1 p.1,p.2.1,gateOfGate v.1.2.1 p.2.2 p.1⟩

theorem One.again (v : One h P x) (p : (P.atPos x).exit h y)
    (l : cols P.T h y = cols P.T h x) : One h P y := by
  have e := v.pull p
  refine ⟨⟨v.1.1,(gateIff (l:=e.1)).mpr ⟨e.2.2,?_⟩,e.2.1⟩,e.1,l.trans v.2.2⟩
  rw [l,v.2.2];omega

variable {f : Nat → Site} {paid dest : Group} {s : Stamp}

def Peak (h : Nat) (f : Nat → Site) (Q : Site) :=
  ∃ i x, One h (f i) x ∧ Draw h ((f i).atPos x) Q

structure Pack (m h : Nat) (f : Nat → Site) (paid dest : Group) : Prop where
  prepare : ∀ i, Prepared h (f i)
  width : ∀ i, (f i).E.m = m
  low : ∀ i x Q, (f i).exit h x → 0 < cols (f i).T h x →
    cols (f i).T h x ≤ cols (f i).T h (f i).r → Draw h ((f i).atPos x) Q → paid Q
  send : ∀ i x Q (s : Stamp) b, One h (f i) x → Draw h ((f i).atPos x) Q →
    pre Q.a s.1 → Supply.before s.1 b → Payment h Q s → dest (Q.lift h s b)

theorem Peak.member (u : Peak h f P) : Level h P := by
  obtain ⟨_,_,_,q⟩ := u;exact q.1

theorem Peak.size (u : Peak h f P) (k : Pack m h f paid dest) : P.E.m = m := by
  obtain ⟨i,_,_,q⟩ := u;exact q.width.trans (k.width i)

theorem Peak.ready (u : Peak h f P) (k : Pack m h f paid dest) : Prepared h P := by
  obtain ⟨i,_,v,d,_,q⟩ := u;exact ((k.prepare i).atPos v.1).pass q d.geo

theorem Peak.laws (u : Peak h f P) (k : Pack m h f paid dest) : Laws h P := by
  obtain ⟨i,_,v,_,_,q⟩ := u
  exact q.laws (Nat.le_of_lt (k.prepare i).high) ((k.prepare i).lawsAt v.1 v.2.1)

theorem Peak.child (u : Peak h f P) (k : Pack m h f paid dest) (e : Step h P Q) :
    Peak h f Q := by
  obtain ⟨i,x,v,_,a,t⟩ := u
  obtain ⟨_,y,g,l,b,r⟩ := e
  have hi := Nat.le_of_lt (k.prepare i).high
  have z := (t.point hi).mpr g.1
  exact ⟨i,y,v.afterPoint z,l,a,t.comp r hi z.2.1⟩

theorem Peak.send (u : Peak h f P) (k : Pack m h f paid dest)
    (hi : pre P.a s.1) (next : Supply.before s.1 b) (pm : Payment h P s) :
    Level (h+1) (P.lift h s b) ∧ dest (P.lift h s b) := by
  obtain ⟨i,x,v,d,a,q⟩ := u
  exact ⟨(((k.prepare i).atPos v.1).raise q d hi next pm).1,
    k.send i x _ s b v ⟨d,a,q⟩ hi next pm⟩

theorem New.bounds (e : New h P y) (p : 0 < cols P.T h P.r) :
    0 < cols P.T h y ∧ cols P.T h y ≤ cols P.T h P.r := by
  obtain ⟨_,n,l,w⟩ := e
  obtain ⟨t,f⟩ := byNumber p
  simp only [f,number] at w
  simp [cols,l,f,w]

theorem Peak.exits (u : Peak h f P) (k : Pack m h f paid dest)
    (e : Family h P Q) :
    Step h P Q ∨ (Peak h f Q ∧ smaller (shade m h Q) (shade m h P)) ∨ paid Q := by
  obtain ⟨y,new,q⟩ := e
  have d := u.member
  have p := (u.ready k).active.1 h (Nat.lt_succ_self _)
  obtain ⟨i,x,v,_,a,t⟩ := u
  have hi := Nat.le_of_lt (k.prepare i).high
  have c := t.exit hi new.1
  have z := c.on t.active
  obtain ⟨lo,hb⟩ := new.bounds p
  have key : cols (f i).T h y = cols P.T h y := t.key z
  have root : cols (f i).T h x = cols P.T h P.r := by rw [t.root];exact t.key t.active
  have back : Draw h ((f i).atPos y) Q := ⟨q.1,a,t.comp q.2.choose_spec hi z⟩
  rcases Nat.lt_or_eq_of_le hb with lt|eq
  · have s := v.2.2
    exact .inr (.inr (k.low i y Q (v.pull c) (key.symm ▸ lo) (by omega) back))
  exact .inl (atHeight d q new.1 eq)

#print axioms Peak.exits
#print axioms Peak.send

theorem Observed.restrictLabel (g : Observed m h A) (l : ∀ Q, A Q → 0 < cols Q.T h Q.r)
    (c : Label m) : Observed m h ((bands m h).slice A c) := by
  refine ⟨fun _ a => g.member a.1,fun _ a => g.width a.1,fun _ a => g.law a.1,?_⟩
  intro P Q e step
  exact ⟨g.child e.1 step,(step.keep (g.width e.1) (l _ e.1)).trans e.2⟩

theorem Pack.observed (k : Pack m h f paid dest) : Observed m h (Peak h f) :=
  ⟨fun _ q => q.member,fun _ q => q.size k,fun _ q => q.laws k,
    fun _ _ q => q.child k⟩

theorem Pack.positive (k : Pack m h f paid dest) (Q) (e : Peak h f Q) :
    0 < cols Q.T h Q.r := (e.ready k).active.1 h (Nat.lt_succ_self _)

theorem familyWell {g : Nat → Site} (v : Well ord (Images (Family h) g)) :
    Well orderSite (Images (Family h) g) := by
  intro f m bad
  have d (i) : Geometry h (f i) := by
    obtain ⟨_,_,_,q⟩ := m i;exact q.1.geo
  exact v f m (fun i j l t => bad _ _ l (((d i).ordEq (d j)).mp t))

theorem Pack.high (k : Pack m h f paid dest) :
    (paths h).obs.High (bands m h) (Peak h f) paid (Family h) ord dest := by
  refine ⟨fun c => (k.observed.restrictLabel k.positive c).facts,?_,?_⟩
  · rintro c P Q ⟨u,e⟩ v
    subst c
    exact u.exits k v
  intro c g mem well
  obtain ⟨s,fresh⟩ := collective (familyWell well)
  obtain ⟨b,t⟩ := after s.1
  have part (i) : Peak h f (g i) := (mem i).1
  have main (i) := (part i).send k (.inr (fresh i).1) t (fresh i).2
  refine ⟨fun i => (g i).lift h s b,fun i => (main i).2,?_⟩
  have step (i) : Change h (g i) s b :=
    ⟨(part i).member.geo,((part i).ready k).high,((part i).ready k).active,.inr (fresh i).1,t⟩
  intro i j l
  have p := (part i).size k
  have q := (part j).size k
  have m := shadeField (step i).geo (step j).geo p q
    ((mem i).2.trans (mem j).2.symm)
  apply ((step i).geo.ordEq (step j).geo).mpr
  apply (liftOrder (step i) (step j) (q.trans p.symm) m).mp
  exact ((main i).1.geo.ordEq (main j).1.geo).mp l

#print axioms Pack.high
end IHMS2.Real
