import DecodingToLWE.Preliminaries.Problems
import DecodingToLWE.Preliminaries.Programs.Wire

/-! # Black-box reductions

A reduction turns any algorithm for one problem into an algorithm for another. It is known by the number of its calls, its further
cost and its loss in advantage. It must work over every larger set of primitives, so it cannot look inside the algorithm. -/

noncomputable section
namespace DecodingToLWE
variable {B : Prims} {X Y X' Y' X'' Y'' : Type} [Layout X] [Layout Y] [Layout X'] [Layout Y'] [Layout X''] [Layout Y'']
  {k k' c c' d e T N : ℕ} {loss loss' : ℝ → ℝ}

/-! ## Calling an algorithm -/

variable (B) in
/-- One program computes `W D` for every `D`, at the cost of `k` calls to `D` and `c` further steps. The algorithm may have a
further input, from `Ω`, which is handed on to each call. -/
def Calls (W : (X → Law Y) → X' → Law Y') (k c : ℕ) : Prop :=
  ∀ (B' : Prims) [Within B B'] (Ω : Type) [Layout Ω] (run : Ω → X → Law Y) (T : ℕ),
    Prog B' (fun p : Ω × X => run p.1 p.2) T → Prog B' (fun p : Ω × X' => W (run p.1) p.2) (k * T + c)

namespace Calls
variable {W : (X → Law Y) → X' → Law Y'}

theorem prog (h : Calls B W k c) {D : X → Law Y} (hD : Prog B D T) : Prog B (W D) (k * T + c) :=
  (Prog.call₂ (@h B (.refl B) X' _ (fun _ => D) T ((hD.call Fn.id.snd).le (by omega))) Fn.id Fn.id).le (by omega)

theorem le (h : Calls B W k c) (hk : k ≤ k') (hc : c ≤ c') : Calls B W k' c' :=
  fun B' _ Ω _ run T program => (h B' Ω run T program).le (by gcongr)

theorem lift {B' : Prims} [i : Within B B'] (h : Calls B W k c) : Calls B' W k c :=
  fun B'' j => @h B'' ⟨fun p => j.lift (i.lift p)⟩

/-- Change the input, and call the algorithm once. -/
theorem pre {f : X' → Law X} (hf : Prog B f c) : Calls B (fun (D : X → Law Y) x => f x >>= D) 1 c :=
  fun B' _ Ω _ run T program => by wire [program, hf]; omega

theorem comp {V : (X' → Law Y') → X'' → Law Y''} (hV : Calls B V k' c') (hW : Calls B W k c) :
    Calls B (fun D => V (W D)) (k' * k) (k' * c + c') :=
  fun B' _ Ω _ run T program => (hV B' Ω (fun ω => W (run ω)) _ (hW B' Ω run T program)).le (le_of_eq (by ring))

end Calls

/-! ## Reductions -/

variable (B) in
/-- **`P` reduces to `Q`.** If no reduction with `k` calls to `D` and `c` further steps has advantage more than `ε` against `P`,
then `D` has advantage at most `loss ε` against `Q`. -/
def Reduces (P : (X' → Law Y') → ℝ) (Q : (X → Law Y) → ℝ) (k c : ℕ) (loss : ℝ → ℝ) : Prop :=
  ∀ D ε, (∀ W : (X → Law Y) → X' → Law Y', Calls B W k c → P (W D) ≤ ε) → Q D ≤ loss ε

variable (B) in
/-- A reduction with one call and no loss. -/
abbrev Tight (P : (X' → Law Y') → ℝ) (Q : (X → Law Y) → ℝ) (c : ℕ) := Reduces B P Q 1 c fun ε => ε

namespace Reduces
variable {O : (X'' → Law Y'') → ℝ} {P : (X' → Law Y') → ℝ} {Q : (X → Law Y) → ℝ}

theorem one {W : (X → Law Y) → X' → Law Y'} (hW : Calls B W k c) (bound : ∀ D ε, P (W D) ≤ ε → Q D ≤ loss ε) :
    Reduces B P Q k c loss := fun D ε fail => bound D ε (fail W hW)

theorem le (r : Reduces B P Q k c loss) (hk : k ≤ k') (hc : c ≤ c') (hl : ∀ ε, loss ε ≤ loss' ε) : Reduces B P Q k' c' loss' :=
  fun D ε fail => (r D ε fun W hW => fail W (hW.le hk hc)).trans (hl ε)

theorem cost (r : Reduces B P Q k c loss) (h : c ≤ d) : Reduces B P Q k d loss := r.le le_rfl h fun _ => le_rfl

theorem trans (r' : Reduces B O P k' c' loss') (r : Reduces B P Q k c loss) :
    Reduces B O Q (k' * k) (k' * c + c') fun ε => loss (loss' ε) :=
  fun D ε fail => r D _ fun W hW => r' (W D) ε fun V hV => fail (fun D => V (W D)) (hV.comp hW)

/-- With one call each, the costs add up. -/
theorem «then» (r' : Reduces B O P 1 c' loss') (r : Reduces B P Q 1 c loss) :
    Reduces B O Q 1 (c' + c) fun ε => loss (loss' ε) := (r'.trans r).le le_rfl (by omega) fun _ => le_rfl

/-! ## Decision problems -/

/-- The paper's "reduces to": an efficient map that sends the real case to the real case, and the uniform case to the
uniform case. -/
theorem of_maps {P : Decision X'} {Q : Decision X} {f : X' → Law X} (hf : Prog B f c) (h1 : P.real >>= f = Q.real)
    (h0 : P.random >>= f = Q.random) : Tight B P.adv Q.adv c :=
  one (.pre hf) fun D _ h => Decision.adv_of_maps h1 h0 D ▸ h

variable {μ ν ρ : Law X} {μ' ν' : Law Y}

theorem of_laws (f : X → Law Y) (hf : Prog B f c) (h1 : μ >>= f = μ') (h0 : ν >>= f = ν') :
    Tight B (Decision.mk μ ν).adv (Decision.mk μ' ν').adv c := of_maps (P := ⟨μ, ν⟩) (Q := ⟨μ', ν'⟩) hf h1 h0

/-- An efficient map may be applied to both sides. -/
theorem laws (r : Reduces B O (Decision.mk μ ν).adv 1 c loss) (f : X → Law Y) (hf : Prog B f d) (h1 : μ >>= f = μ')
    (h0 : ν >>= f = ν') : Reduces B O (Decision.mk μ' ν').adv 1 (c + d) loss := r.then (of_laws f hf h1 h0)

end Reduces
end DecodingToLWE
