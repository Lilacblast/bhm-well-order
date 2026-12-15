import IHMS2Z2.BM4ChartObservationBranch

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

open OP Machine Inner Mirror
open Inner.Word Inner.Letter
namespace Arithmetic.Board
variable {X : Real M} {K : Tables} {w : Nat} (b : Board (model hM X) K w)
variable {i j k l n m x y z p q : Num M}
variable {f g : OrdType hM → Num M} {U V : OrdType hM → Obj hM X}
variable {P Q R A B : Obj hM X}

variable {h u : Nat} {D E Y Z : Obj hM X}


variable {d : 0 < w}

open Boundary
local notation "Ω" => lex (order hM X)

def Along (d : 0 < w) (h : Nat) (P : Obj hM X) (y : Num M) (T U : Obj hM X) :=
  (∀ z, b.Portion h P y z → (Ω).le T (b.atCol d h P z)) ∧
    (Ω).le U (b.atCol d h P y)

def Seen (d : 0 < w) (h : Nat) (P T U : Obj hM X) :=
  ∃ A, b.Samples d h P A ∧ (Ω).le T (left A) ∧ (Ω).le U (right A)

theorem seenIff : b.Seen d h P A B ↔
    ∃ y, b.Visit h P y ∧ b.Along d h P y A B := by
  constructor
  · rintro ⟨q,⟨y,v,e⟩,t,l⟩
    rw [e.1.2.2] at l
    exact ⟨y,v,fun z p => (Ω).tr t (e.1.2.1 z p),l⟩
  rintro ⟨y,v,s,l⟩
  obtain ⟨q,e⟩ := b.sampleExists d v
  obtain ⟨x,f,r⟩ := e.1.1
  refine ⟨q,⟨y,v,e⟩,?_,?_⟩
  · rw [←r];exact s x f
  rw [e.1.2.2];exact l

def Through (d : 0 < w) (h : Nat) (a P T U : Obj hM X) :=
  ((Ω).le T (cut w h a (b.value d P)) ∧ (Ω).le U (cut w h a (b.value d P))) ∨
  ∃ B, b.Samples d h P B ∧ (Ω).le T (cut w h a (left B)) ∧
    (Ω).le U (cut w h a (right B))

variable {a : Obj hM X}

theorem passThrough (d : 0 < w) (a : Obj hM X) (g : b.Geom h P)
    (l : (Ω).le A (b.value d P) ∧ (Ω).le B (b.value d P) ∨ b.Seen d h P A B) :
    b.Through d h a P A B := by
  rcases l with k|⟨s,⟨y,v,r⟩,t,u⟩
  · have m := b.printedRaw d (b.siteStock _ _ g.2) g.1.2
    have z : (Ω).le (b.value d P) (cut w h a (b.value d P)) := by
      have f := rawNote m
      exact (Ω).tr (f.symm.le _) ((Ω).tr (cutUp w h a (Boundary.normal _))
        (cutMono w h a (f.le _)))
    exact .inl ⟨(Ω).tr k.1 z,(Ω).tr k.2 z⟩
  refine .inr ⟨s,⟨y,v,r⟩,(Ω).tr t ?_,(Ω).tr u ?_⟩
  · obtain ⟨z,_,e⟩ := r.1.1
    rw [←e]
    exact cutUp w h a (Boundary.normal _)
  rw [r.1.2.2]
  exact cutUp w h a (Boundary.normal _)

theorem throughMono (h) (a : Obj hM X) (l : b.LE d P Q)
    (f : Inner.Seq.Dom (fun s t => (Ω).le (left s) (left t) ∧ (Ω).le (right s) (right t))
      (b.Samples d h P) (b.Samples d h Q))
    (r : b.Through d h a P A B) : b.Through d h a Q A B := by
  rcases r with ⟨u,v⟩|⟨s,g,t,u⟩
  · exact .inl ⟨(Ω).tr u (cutMono w h a l),(Ω).tr v (cutMono w h a l)⟩
  obtain ⟨m,k,c,y⟩ := f _ g
  exact .inr ⟨m,k,(Ω).tr t (cutMono w h a c),(Ω).tr u (cutMono w h a y)⟩

end Arithmetic.Board
#print axioms Arithmetic.Board.seenIff
#print axioms Arithmetic.Board.passThrough
#print axioms Arithmetic.Board.throughMono

end IHMS2.Internal.Chart
