import IHMS2.SupplyRank
import IHMS2.LayerInduction

namespace IHMS2.Supply

universe u v
structure Encoding (X : Type u) where
  write : X → Bytes
  faithful : Injective write

namespace Encoding

variable {X : Type u} {Y : Type v}

def nat : Encoding Nat where
  write := fun i _ => i
  faithful := fun _ _ e => congrFun e 0

def bytes : Encoding Bytes where
  write := id
  faithful := fun _ _ e => e

def rank : Encoding Rank where
  write x := x.val
  faithful := fun _ _ e => Subtype.ext e

def prod (a : Encoding X) (b : Encoding Y) : Encoding (X × Y) where
  write x i := pair (a.write x.1 i) (b.write x.2 i)
  faithful := by
    intro x y e
    apply Prod.ext
    · exact a.faithful (funext fun i => (pairUnique (congrFun e i)).1)
    exact b.faithful (funext fun i => (pairUnique (congrFun e i)).2)

def narrow (a : Encoding X) {f : Y → X} (h : Injective f) : Encoding Y where
  write y := a.write (f y)
  faithful := fun _ _ e => h (a.faithful e)

noncomputable def seq (a : Encoding X) : Encoding (Nat → X) where
  write f n := a.write (f (unpair n).1) (unpair n).2
  faithful := by
    intro x y e
    funext i
    apply a.faithful;funext j
    simpa only [unpairPair] using congrFun e (pair i j)

def stamp : Encoding Stamp := rank.prod bytes

end Encoding

/-- Raw code of a marked physical source, a floor, and an address.
Rows and columns may be extended out to all naturals. -/
abbrev Page := (Nat × Nat × Rank) × (Nat → Nat → Nat × Stamp × Nat) × Nat

noncomputable def pages : Encoding Page :=
  (Encoding.nat.prod (Encoding.nat.prod Encoding.rank)).prod
    ((Encoding.nat.prod (Encoding.stamp.prod Encoding.nat)).seq.seq.prod Encoding.nat)

variable {X : Type u} {Y : Type v}

noncomputable def entry (C : Encoding X) (base : X) (s : Stamp) : Nat → X :=
  inverse C.seq.write (fun _ => base) s.2

theorem register (C : Encoding X) (base : X) (f : Nat → X) (a : Nat → Rank) :
    ∃ s, (∀ i, before (a i) s.1) ∧ entry C base s = f := by
  obtain ⟨r,g⟩ := beyond a
  exact ⟨(r,C.seq.write f),g,inverseLeft C.seq.faithful _ _⟩

def Im (I : X → Y → Prop) (f : Nat → X) (y : Y) := ∃ i, I (f i) y

noncomputable def menu (C : Encoding X) (base : X) (V : Y → Y → Prop)
    (I : X → Y → Prop) (s : Stamp) (y : Y) :=
  Well V (Im I (entry C base s)) ∧ Im I (entry C base s) y

theorem menuWell (C : Encoding X) (base : X) (V : Y → Y → Prop)
    (I : X → Y → Prop) (s : Stamp) : Well V (menu C base V I s) := by
  intro f m
  exact (m 0).1 f (fun i => (m i).2)

theorem menuSupply (C : Encoding X) (base : X) (V : Y → Y → Prop)
    (I : X → Y → Prop) (f : Nat → X) (a : Nat → Rank)
    (h : Well V (Im I f)) :
    ∃ s : Stamp, (∀ i, before (a i) s.1) ∧ menu C base V I s = Im I f := by
  obtain ⟨s,g,e⟩ := register C base f a
  refine ⟨s,g,?_⟩
  funext y;apply propext;unfold menu;rw [e]
  exact ⟨And.right,fun k => ⟨h,k⟩⟩

#print axioms menuSupply
#print axioms menuWell
#print axioms pages
end IHMS2.Supply
