import IHMS2Z2.BM4ChartArithmeticLanguage

namespace IHMS2.Internal.Chart

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4
open DiagramFormula (N S NT ST)
open Z2BM4.DiagramColumns (Num Real member column below pair zero succ)
open Z2BM4.DiagramPairing (below_trans below_irrefl below_trichotomy)
variable {M : Structure.{0,0,0,0} sig} {B F G : SortContext sig} {s t : sig.SortSymbol}

namespace FiniteRules
variable {D E : Type} {p q : (D → Prop) → Prop}

/-- Truth has a finite positive witness. -/
def Supported (p : (D → Prop) → Prop) :=
  ∀ S, p S → ∃ xs : List D, (∀ y, y ∈ xs → S y) ∧
    ∀ T, (∀ y, y ∈ xs → T y) → p T

theorem Supported.test (r : Prop) : Supported (fun _ : D → Prop => r) :=
  fun _ h => ⟨[],(fun _ f => nomatch f),fun _ _ => h⟩

theorem Supported.atom (n : D) : Supported (fun S => S n) := by
  intro S s
  exact ⟨[n],fun x l => by rw [List.mem_singleton.mp l];exact s,fun _ t => t _ List.mem_cons_self⟩

theorem Supported.both (a : Supported p) (b : Supported q) :
    Supported (fun S => p S ∧ q S) := by
  intro S m
  obtain ⟨xs,f,g⟩ := a S m.1
  obtain ⟨ys,l,r⟩ := b S m.2
  exact ⟨xs ++ ys,fun _ h => (List.mem_append.mp h).elim (f _) (l _),
    fun T k => ⟨g T (fun _ h => k _ (List.mem_append.mpr (.inl h))),
      r T (fun _ h => k _ (List.mem_append.mpr (.inr h)))⟩⟩

theorem Supported.either (a : Supported p) (b : Supported q) :
    Supported (fun S => p S ∨ q S) := by
  rintro S (m|m)
  · obtain ⟨xs,f,g⟩ := a S m
    exact ⟨xs,f,fun T k => .inl (g T k)⟩
  obtain ⟨ys,f,g⟩ := b S m
  exact ⟨ys,f,fun T k => .inr (g T k)⟩

theorem Supported.witness {p : (D → Prop) → E → Prop} (a : ∀ e, Supported (fun S => p S e)) :
    Supported (fun S => ∃ e, p S e) := by
  rintro S ⟨e,m⟩
  obtain ⟨xs,f,g⟩ := a e S m
  exact ⟨xs,f,fun T k => ⟨e,g T k⟩⟩

def LocalRule (r : Rule D) := ∀ n, Supported (fun S => r S n)

theorem LocalRule.mono {r : Rule D} (v : LocalRule r) : positive r := by
  intro S T d i u
  obtain ⟨_,f,g⟩ := v i S u
  exact g T (fun y t => d _ (f y t))

theorem LocalRule.closed {r : Rule Nat} {bit : Nat → Nat → Prop}
    (v : LocalRule r) (c : Codes bit) :
    respects r (derived bit r) :=
  FiniteRules.closed c v.mono (fun _ i => v i _)

end FiniteRules
open FiniteRules

macro "support_rule" : tactic =>
  `(tactic| first
    | apply Supported.test
    | apply Supported.atom
    | apply Supported.both
    | apply Supported.either
    | apply Supported.witness;intro)

#print axioms FiniteRules.LocalRule.closed

end IHMS2.Internal.Chart
