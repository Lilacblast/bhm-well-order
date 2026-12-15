import BHM.EngineExpansion

namespace BHM.Engine
open IHMS2 IHMS2.Columns IHMS2.Copies IHMS2.Spine
variable {M N : Rows} {L R : Matrix} {p n k i j b s r d t x y h u w m : Nat}
variable {a b' : Data} {X Y Z : Option Data}

def expandArray (a : Data) (k : Nat) : Data :=
  expand (rows (read a)) (width a) (a.length-1) k

theorem expandArrayCorrect (t : proper a) (l : a.length = p+1)
    (g : Invariant (read a)) (k) :
    proper (expandArray a k) ∧ Next (rows (read a)) p k (read (expandArray a k)) := by
  obtain ⟨M,v,o,_⟩ := g.index ((readLen _).trans l)
  have f := stored a
  rw [l] at f
  rw [expandArray,l,Nat.add_sub_cancel]
  exact expandCorrect f (positiveWidth t l) (v.valid _) o k


def decode : Option Data → Option Matrix := Option.map read

def Proper (X : Option Data) := ∀ a, X = some a → proper a

def step : Option Data → Nat → Option Data
  | none,k => some (pack (k+1) [zero,ones (k+1)])
  | some [],_ => some []
  | some (x::xs),k => some (expandArray (x::xs) k)

theorem stepCorrect (t : Proper X) (g : BHM.Standard (decode X)) (k) :
    Proper (step X k) ∧ BHM.FS (decode X) k (decode (step X k)) := by
  cases X with
  | none =>
    constructor
    · rintro a e;cases e
      exact properPack (Nat.succ_pos _) _
    change BHM.FS none k (some (read (pack (k+1) _)))
    rw [packId (apexShape _).2]
    exact .limit _
  | some a =>
    cases a with
    | nil => exact ⟨t,.zero k⟩
    | cons x xs =>
      obtain ⟨pr,ok⟩ := expandArrayCorrect (t _ rfl) (p:=xs.length) rfl g.valid k
      exact ⟨fun a e => by cases e;exact pr,.expand (readLen (x::xs)) ok⟩

theorem stepStandard (t : Proper X) (a : BHM.Standard (decode X)) (k) :
    Proper (step X k) ∧ BHM.Standard (decode (step X k)) := by
  obtain ⟨pr,ok⟩ := stepCorrect t a k
  exact ⟨pr,.move a ok⟩

#print axioms stepCorrect
#print axioms stepStandard
end BHM.Engine
