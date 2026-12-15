import IHMS2Z2.BM4ChartNumberVariables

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

theorem NumExpr.use (s : NumExpr X f) {P : OrdType hM → OrdType hM → Prop}
    (t : Form X (fun v => P (fst v) (snd v))) :
    Form X (fun v => P v (natO hM (f v))) := by
  have r := s (input X).fst (input X).snd
  apply (Scheme.existsO (F := fun v i => i = natO hM (f v) ∧ P v i) (r.and t)).congr
  intro v
  simp

theorem NumExpr.two (s : NumExpr X f) (t : NumExpr X g)
    {P : OrdType hM → OrdType hM → OrdType hM → Prop}
    (r : Form X (fun v => P (fst (fst v)) (snd (fst v)) (snd v))) :
    Form X (fun v => P v (natO hM (f v)) (natO hM (g v))) := by
  apply NumExpr.use s (P := fun v i => P v i (natO hM (g v)))
  exact NumExpr.use (NumExpr.pull t (input X).fst) (P := fun v j => P (fst v) (snd v) j) r

theorem NumExpr.eq (s : NumExpr X f) (t : NumExpr X g) : Form X (fun v => f v = g v) := by
  apply Scheme.congr (p := fun v => natO hM (f v) = natO hM (g v)) _ (fun _ => nequiv)
  apply NumExpr.two s t (P := fun _ x y => x = y)
  exact (input X).fst.snd.eq (input X).snd

theorem NumExpr.lt (s : NumExpr X f) (t : NumExpr X g) : Form X (fun v => below (f v) (g v)) := by
  apply Scheme.congr (p := fun v => ol (natO hM (f v)) (natO hM (g v))) _ (fun _ => nat_lt)
  apply NumExpr.two s t (P := fun _ => ol)
  exact (input X).fst.snd.lt (input X).snd

theorem NumExpr.oracle (s : NumExpr X f) : Form X (fun v => member (f v) X) := by
  apply Scheme.congr (p := fun v => Arithmetic hM X (tag hM 1) (natO hM (f v)) v)
  · apply NumExpr.use s (P := fun v x => Arithmetic hM X (tag hM 1) x v)
    exact (input X).snd.query (input X).fst 1
  intro x
  simp [Arithmetic,nequiv]

theorem NumExpr.bit (s : NumExpr X f) (i : Var X k) : Form X (fun v => Inner.bit X (k v) (f v)) := by
  apply NumExpr.use s (P := fun v x => Eval (Base (Arithmetic hM X)) (k v) x x)
  exact (i.comp (input X).fst).read (input X).snd

theorem NumExpr.succ (s : NumExpr X f) : NumExpr X (fun v => DiagramColumns.succ (f v)) := by
  intro a b u w
  apply Scheme.congr (p := fun v => Arithmetic hM X (tag hM 2) (natO hM (f (a v))) (b v))
  · apply NumExpr.use (NumExpr.pull s u) (P := fun v x => Arithmetic hM X (tag hM 2) x (b v))
    exact (input X).snd.query (w.comp (input X).fst) 2
  intro x
  simp [Arithmetic,nequiv]

theorem NumExpr.op (s : NumExpr X f) (t : NumExpr X g) (n : Nat)
    (op : Num M → Num M → Num M)
    (h : ∀ m k z, Arithmetic hM X (tag hM n) (pack (natO hM m) (natO hM k)) z ↔
      z = natO hM (op m k)) : NumExpr X (fun v => op (f v) (g v)) := by
  intro a b u w
  apply Scheme.congr (p := fun v => Arithmetic hM X (tag hM n)
    (pack (natO hM (f (a v))) (natO hM (g (a v)))) (b v)) _ (fun _ => h _ _ _)
  apply NumExpr.two (NumExpr.pull s u) (NumExpr.pull t u)
    (P := fun v x y => Arithmetic hM X (tag hM n) (pack x y) (b v))
  exact ((input X).fst.snd.pack (input X).snd).query (w.comp (input X).fst.fst) n

theorem NumExpr.plus (s : NumExpr X f) (t : NumExpr X g) :
    NumExpr X (fun v => Chart.plus (f v) (g v)) := by
  apply NumExpr.op s t 3 Chart.plus
  intro m n z
  simp [Arithmetic,pair_inj,and_assoc]

theorem NumExpr.times (s : NumExpr X f) (t : NumExpr X g) :
    NumExpr X (fun v => Chart.times (f v) (g v)) := by
  apply NumExpr.op s t 4 Chart.times
  intro m n z
  simp [Arithmetic,pair_inj,and_assoc]

theorem NumExpr.pair (s : NumExpr X f) (t : NumExpr X g) :
    NumExpr X (fun v => DiagramColumns.pair (f v) (g v)) := by
  apply NumExpr.op s t 5 DiagramColumns.pair
  intro m n z
  simp [Arithmetic,pair_inj,and_assoc]

end Inner
#print axioms Inner.NumExpr.oracle
#print axioms Inner.NumExpr.pair

end IHMS2.Internal.Chart
