import IHMS2Z2.BM4ChartTicketWords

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

namespace Letter
open scoped Classical
variable {P Q R s t : Obj hM X}

noncomputable def mark (s : Obj hM X) (n : Num M) := field (zero M) s n
noncomputable def num (hM : Theory.Models M Z2) (X : Real M) (n : Num M) :=
  field (succ (succ (zero M))) (token hM X (zero M)) n
noncomputable def stop (hM : Theory.Models M Z2) (X : Real M) :=
  field (succ (zero M)) (token hM X (zero M)) (zero M)

theorem kindLT (d : below (kind A) (kind B)) : (order hM X).Lt A B := by
  intro e
  have f := ((compare _ _ _).mp e)
  exact f.elim (fun l => below_irrefl hM _ (below_trans hM d l))
    (fun l => (below_ne hM d) l.1.symm)

theorem markStop (s : Obj hM X) (n : Num M) : (order hM X).Lt (mark s n) (stop hM X) := by
  apply kindLT
  rw [mark,stop,kind_field,kind_field]
  exact self_succ hM _

theorem stopNum (hM : Theory.Models M Z2) (X : Real M) (n : Num M) :
    (order hM X).Lt (stop hM X) (num hM X n) := by
  apply kindLT
  rw [stop,num,kind_field,kind_field]
  exact self_succ hM _

theorem markNum (s : Obj hM X) (n m : Num M) : (order hM X).Lt (mark s n) (num hM X m) :=
  (order hM X).ltTr (markStop s n) (stopNum hM X m)

theorem markLt (u : (Tape.stamps hM X).Lt s t) (n m : Num M) :
    (order hM X).Lt (mark s n) (mark t m) := by
  intro w
  have k := (describe _ _ _).mp w
  rw [mark,mark,kind_field,kind_field,name_field,name_field] at k
  exact u (k.2 (self_succ hM _)).1

theorem payloadLE (s : Obj hM X) (i n m : Num M) :
    (order hM X).le (field i s n) (field i s m) ↔ below n (succ m) := by
  rw [order,describe,kind_field,kind_field,name_field,name_field,payload_field,payload_field]
  have r := (Tape.stamps hM X).refl s
  have t := self_succ hM i
  exact ⟨fun k => (k.2 t).2 r,fun l => ⟨t,fun _ => ⟨r,fun _ => l⟩⟩⟩

theorem bare (s : Obj hM X) (n m : Num M) :
    (order hM X).le (mark s n) (mark s m) ↔
    (order hM X).le (num hM X n) (num hM X m) := by
  unfold mark num
  rw [payloadLE,payloadLE]

theorem numLE (hM : Theory.Models M Z2) (X : Real M) (n m : Num M) :
    (order hM X).le (num hM X n) (num hM X m) ↔ below n (succ m) := payloadLE ..

theorem addLE (hM : Theory.Models M Z2) (X : Real M) (i n m : Num M) :
    (order hM X).le (num hM X (plus i n)) (num hM X (plus i m)) ↔
    (order hM X).le (num hM X n) (num hM X m) := by
  rw [numLE,numLE,below_succ hM,below_succ hM]
  exact or_congr (DiagramPairing.below_add_left_iff hM i n m)
    ⟨DiagramPairing.add_left_injective hM,congrArg (plus i)⟩

theorem numLT (hM : Theory.Models M Z2) (X : Real M) (l : below n m) :
    (order hM X).Lt (num hM X n) (num hM X m) := by
  intro w
  rcases (below_succ hM _ _).mp ((numLE ..).mp w) with p|p
  · exact below_irrefl hM _ (below_trans hM l p)
  exact below_ne hM l p.symm

end Letter
end Inner
#print axioms Inner.Letter.addLE
#print axioms Inner.Letter.bare

end IHMS2.Internal.Chart
