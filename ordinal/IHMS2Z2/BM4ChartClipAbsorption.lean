import IHMS2Z2.BM4ChartIntervalClipping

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

open OP Machine
variable {X : Real M}

namespace Inner

variable {i j k : OrdType hM → OrdType hM} {f g : OrdType hM → Num M}
variable {p r : OrdType hM → Prop}

variable {U V W : OrdType hM → SetOf hM X}

variable {R S T : SetOf hM X}

variable {L : Num M → SetOf hM X → SetOf hM X → Prop}
variable {i' j' n m : Num M}
open DiagramColumns (below_succ below_zero)

variable {A B C D F G Y Z : Obj hM X}
variable {E H : Obj hM X → Obj hM X → Prop}

namespace Boundary
open scoped Classical
open Word

variable {S : Scale hM X} {e : Obj hM X}
variable {hit test : Num M → Obj hM X → Prop} {k l : Num M}

def Same (A B : Obj hM X) :=
  ∀ i, (below i (len A) ↔ below i (len B)) ∧ (below i (len A) → item A i = item B i)

theorem sameDef : Binary (@Same M hM X) := by
  intro _ _ _ _
  unfold Same
  repeat' first | apply lenDef | apply itemDef | code_rule

theorem Same.symm (s : Same A B) : Same B A :=
  fun i => ⟨(s i).1.symm,fun u => ((s i).2 ((s i).1.mpr u)).symm⟩

theorem Same.trans (s : Same A B) (r : Same B C) : Same A C :=
  fun i => ⟨(s i).1.trans (r i).1,fun u => ((s i).2 u).trans ((r i).2 ((s i).1.mp u))⟩

theorem Same.le (s : Same A B) (S : Scale hM X) : (lex S).le A B := by
  intro i _ h
  exact ⟨(s i).1.mp h,by rw [(s i).2 h];exact S.refl _⟩

theorem congr (e : Obj hM X) (d : Invariant hit) (f : Invariant test)
    (s : Same A B) (u : ∀ i, below i (len A) → (hit i (item A i) ↔ test i (item B i))) :
    Same (clip e hit A) (clip e test B) := by
  intro i
  rw [live _ d,live _ f,atPos _ d,atPos _ f]
  constructor
  · constructor
    · exact fun ⟨l,q⟩ => ⟨(s i).1.mp l,fun j p b =>
        q _ p ((u j (below_trans hM p l)).mpr b)⟩
    rintro ⟨l,q⟩
    have v := (s i).1.mpr l
    exact ⟨v,fun j p b => q _ p ((u j (below_trans hM p v)).mp b)⟩
  intro v
  unfold output
  by_cases p : hit i (item A i)
  · rw [if_pos p,if_pos ((u i v.1).mp p)]
  rw [if_neg p,if_neg (mt (u i v.1).mpr p),(s i).2 v.1]

theorem Same.clipBoth (s : Same A B) (e : Obj hM X) (d : Invariant hit) :
    Same (clip e hit A) (clip e hit B) :=
  congr e d d s (fun i t => by rw [(s i).2 t])

theorem absorb (e : Obj hM X) (d : Invariant hit) (f : Invariant test)
    (z : ∀ i, hit i e) (u : ∀ i x, test i x → hit i x) (A : Obj hM X) :
    Same (clip e hit (clip e test A)) (clip e hit A) := by
  have w (i) : hit i (item (clip e test A) i) ↔ hit i (item A i) := by
    rw [atPos _ f,output]
    split
    · exact iff_of_true (z _) (u _ _ ‹_›)
    exact Iff.rfl
  intro i
  rw [live _ d,live _ d,atPos _ d,atPos _ d]
  constructor
  · unfold Visible
    rw [live _ f]
    exact ⟨fun ⟨⟨l,_⟩,q⟩ => ⟨l,fun j p b => q _ p ((w _).mpr b)⟩,
      fun ⟨l,q⟩ => ⟨⟨l,fun j p b => q _ p (u _ _ b)⟩,fun j p b => q _ p ((w _).mp b)⟩⟩
  intro _
  rw [output,output]
  by_cases p : hit i (item A i)
  · rw [if_pos p,if_pos ((w _).mpr p)]
  rw [if_neg p,if_neg (mt (w _).mp p),atPos _ f,output,if_neg (mt (u _ _) p)]

theorem length (e : Obj hM X) (d : Invariant hit) (A : Obj hM X) :
    below (len (clip e hit A)) (succ (len A)) := by
  rw [below_succ hM]
  rcases below_trichotomy hM (len (clip e hit A)) (len A) with p|p|p
  · exact .inl p
  · exact .inr p
  exact (below_irrefl hM _ ((live e d _ _).mp p).1).elim

end Boundary
end Inner
#print axioms Inner.Boundary.absorb
#print axioms Inner.Boundary.Same.clipBoth

end IHMS2.Internal.Chart
