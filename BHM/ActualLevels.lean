import BHM.HighSites
import IHMS2.EmptyObservation

namespace IHMS2.Real
open Supply Marked Copies Link Cell

variable {P Q R : Site} {T : Canvas} {x y z w h i k j m n : Nat} {a b : Rank} {A : Group}

def Domain (m h : Nat) (P : Site) := Level h P ∧ P.E.m = m

def Actual (m h : Nat) (P : Site) :=
  Level h P ∧ ∃ (E : Layout), ∃ M a b r, E.m = m ∧ BSource M E.n E.len ∧
    blank (encode M) E.m ∧ Project h b (source E M a r) P

noncomputable def layer (m h : Nat) : Layer Site Token (Label m) where
  obs := (paths h).obs
  colors := bands m h
  domain := Domain m h
  actual := Actual m h
  inside := by
    rintro P ⟨q,E,M,a,b,r,w,_,_,e⟩
    exact ⟨q,congrArg Layout.m e.layout |>.trans w⟩
  child := Child h
  exit := Family h

theorem Actual.width (v : Actual m h P) : P.E.m = m :=
  ((layer m h).inside v).2

theorem Actual.openLaw (v : Actual m h P) : OpenLaw h P := by
  obtain ⟨d,E,M,a,b,r,_,s,p,e⟩ := v
  have l := d.geo.first.2.1
  rw [e.layout] at l
  exact sourceOpen s p d.geo.first.1 l e

theorem Actual.positive (v : Actual m h P) (p : P.on h x) : 0 < cols P.T h x := by
  obtain ⟨d,E,M,a,b,r,_,_,_,e⟩ := v
  have l : h ≤ (source E M a r).E.m := e.layout ▸ d.geo.first.2.1
  rw [← e.key ((e.same l _).mpr p)]
  exact Nat.succ_pos _

theorem Actual.closed (v : Actual m h P) (p : P.on h x) (g : Draw h (P.atPos x) Q) :
    Actual m h Q := by
  obtain ⟨d,E,M,a,b,r,w,s,pad,e⟩ := v
  have l : h ≤ (source E M a r).E.m := e.layout ▸ d.geo.first.2.1
  exact ⟨g.1,E,M,a,b,x,w,s,pad,e.comp g.2.choose_spec l ((e.same l _).mpr p)⟩

theorem Actual.prepare (v : Actual m h P) (l : h < m) : Prepared h P := by
  have p := v.1.geo.first.2.2
  refine ⟨v.width.symm ▸ l,⟨?_,memLast ..,p.2.2⟩,v.1.geo.bounded,v.openLaw.step,?_⟩
  · intro i b
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ b) with u|u
    · exact p.1 _ u
    subst i;exact v.positive p
  intro w s n e tagAt
  have t := v.positive (e.on p)
  simp [cols,tagAt] at t

theorem actualObserved (m h) : Observed m h (Actual m h) :=
  ⟨fun _ p => p.1,fun _ p => p.width,fun _ p => p.openLaw.band,by
    rintro P Q g ⟨_,x,t,u⟩;exact g.closed t.1.2.1 u⟩

theorem actualFacts (m h) (c : Label m) :
    (paths h).obs.Facts ((bands m h).slice (Actual m h) c) :=
  ((actualObserved m h).restrictLabel (fun _ v => v.positive v.1.geo.first.2.2) c).facts

theorem Actual.send {s : Stamp} (v : Actual m h P) (lt : h < m)
    (p : P.on h x) (q : Draw h (P.atPos x) Q) (fresh : pre Q.a s.1)
    (next : Supply.before s.1 b) (due : Payment h Q s) :
    Actual m (h+1) (Q.lift h s b) := by
  obtain ⟨d,E,M,u,t,r,w,z,pad,e⟩ := v
  have l : h < E.m := w.symm ▸ lt
  have g := e.comp q.2.choose_spec (Nat.le_of_lt l) ((e.same (Nat.le_of_lt l) _).mpr p)
  have n : x < E.n := ((e.same (Nat.le_of_lt l) _).mpr p).2.2
  obtain ⟨member,y⟩ := (prepareSource z pad d.geo.first.1 l n u).raise g q.1 fresh next due
  exact ⟨member,E,M,u,t,x,w,z,pad,y⟩

theorem OpenLaw.rise (d : OpenLaw h P) (v : P.on h x)
    (e : Edge (cols P.T) h P.r x) : cols P.T h x ≤ cols P.T h P.r + 1 := by
  obtain ⟨u,p⟩ := d.get
  have l := p.rise v.self v (by rw [keyPaint];exact e)
  rw [keyPaint] at l;exact l

theorem Actual.direct (d : Actual m h P) (v : P.on h x) (e : Edge (cols P.T) h P.r x)
    (l : h < m) (lt : cols P.T h P.r < cols P.T h x) :
    One h P x := by
  have u := d.openLaw.rise v e
  have g := (d.prepare l).active
  exact ⟨⟨g.1,(gateIff (l:=e.2.1)).mpr ⟨(edgeExit e v.2.2).2.2,lt⟩,v.2.2⟩,e.2.1,by omega⟩
#print axioms actualFacts
#print axioms Actual.send

variable {f : Nat → Site} {c : Label m}

def Outside (m h : Nat) (c : Label m) (f : Nat → Site) (Q : Site) :=
  Images (Step h) f Q ∨ (bands m h).lower (Actual m h) c Q

theorem outside (v : ∀ i, (bands m h).slice (Actual m h) c (f i)) (i x)
    (e : (f i).exit h x) (le : cols (f i).T h x ≤ cols (f i).T h (f i).r)
    (q : Draw h ((f i).atPos x) Q) : Outside m h c f Q := by
  have d := (v i).1
  rcases notHigher d.1 q d.width (d.positive d.1.geo.first.2.2) e le with st|l
  · exact .inl ⟨i,st⟩
  exact .inr ⟨d.closed (e.on d.1.geo.first.2.2) q,(v i).2 ▸ l⟩

theorem downPack (l : h < m) (v : ∀ i, (bands m h).slice (Actual m h) c (f i)) :
    Pack m h f (Outside m h c f) (Actual m (h+1)) := by
  refine ⟨fun i => (v i).1.prepare l,fun i => (v i).1.width,
    fun i x _ e _ le q => outside v i x e le q,?_⟩
  intro i x Q s b p q z t u
  exact (v i).1.send l (p.1.lower (Nat.le_succ _)) q z t u

theorem downStep (l : h < m) : (layer m h).Down (layer m (h+1)) := by
  refine ⟨actualFacts m h,?_⟩
  intro t g v
  have d : ∀ i, (bands m h).slice (Actual m h) t (g i) := v
  refine ⟨Peak h g,(downPack l d).high,?_⟩
  rintro Q ⟨i,x,p,e,q⟩
  rcases Nat.lt_or_ge (cols (g i).T h (g i).r) (cols (g i).T h x) with u|u
  · exact .inl ⟨i,x,(d i).1.direct p e l u,q⟩
  exact .inr (outside d i x (edgeExit e p.2.2) u q)

theorem lastRow (m) : (layer m m).FinalRow := by
  refine ⟨actualFacts m m,?_⟩
  rintro P Q d ⟨x,p,e,q⟩
  have a : Actual m m P := d
  have same (j) (l : m ≤ j) : P.T j P.r = P.T j x :=
    (a.1.geo.pad (a.width ▸ l) P.r).trans (a.1.geo.pad (a.width ▸ l) x).symm
  have b := edgeExit e p.2.2
  have ht : cols P.T m x = cols P.T m P.r := by unfold cols;rw [same m (Nat.le_refl _)]
  exact ⟨a.1,x,b.firstPoint ⟨e.2.1,p,⟨b.same ht⟩⟩,q⟩

#print axioms downStep
#print axioms lastRow
end IHMS2.Real
