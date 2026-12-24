import Shared.LinearAlgebra.Logb
import Shared.Probability.Independence
import Shared.ProofSystems.Bazzi.Sandwich
/-!
# Bazzi's theorem

Uniform bits that are `O(log²(M/ε))`-wise independent `ε`-fool every CNF with `M` clauses (`ProofSystems.bazzi`). Wide clauses
are almost always true under either distribution, so they can be dropped, and `Sandwich` treats the narrow ones.
-/
noncomputable section
namespace ProofSystems
open Finset Cube

namespace Bazzi
variable {V : Type} [DecidableEq V] [Fintype V] {μ : Law (V → Bool)} {k : ℕ}

/-- A clause on at least `w` variables is false with probability at most `1 / 2ʷ`. -/
theorem pr_fails_le (hμ : μ.KWiseUniform k) {w : ℕ} (hk : w ≤ k) {C : Clause V} (wide : w ≤ C.vars.card) :
    μ.pr (¬C.Holds ·) ≤ 1 / 2 ^ w := by
  obtain ⟨S, hS, card⟩ := exists_subset_card_eq wide
  let bad (v : S) : Bool := decide ((v.1, false) ∈ C)
  calc _ ≤ (μ.map fun x (v : S) => x v).pr (· = bad) := μ.pr_mono fun x hx => funext fun v => by
        obtain ⟨⟨u, b⟩, hl, e⟩ := List.mem_map.1 (List.mem_toFinset.1 (hS v.2))
        have wrong : (v.1, x v) ∉ C := fun h => hx ⟨_, h, rfl⟩
        cases b <;> cases h : x v <;> simp_all [bad]
    _ = _ := by rw [hμ S (card ▸ hk), pr_unif_eq]; simp [card]

/-- Dropping the wide clauses changes little. -/
theorem pr_narrow_le (hμ : μ.KWiseUniform k) {w : ℕ} (hk : w ≤ k) (Φ : CNF V) :
    μ.pr (CNF.Holds (Φ.filter fun C => C.vars.card ≤ w)) ≤ μ.pr Φ.Holds + Φ.length * (1 / 2 ^ w) := by
  let wide := Φ.toFinset.filter fun C : Clause V => w ≤ C.vars.card
  have some_fails : (μ.pr fun x => ∃ C ∈ wide, ¬Clause.Holds C x) ≤ Φ.length * (1 / 2 ^ w) :=
    (μ.pr_exists_mem_le_card_mul wide fun C hC => pr_fails_le hμ hk (mem_filter.1 hC).2).trans <|
      mul_le_mul_of_nonneg_right (by exact_mod_cast (card_filter_le _ _).trans (List.toFinset_card_le Φ)) (by positivity)
  refine le_trans (μ.pr_le_add fun x hx => ?_) (add_le_add le_rfl some_fails)
  refine or_iff_not_imp_right.2 fun h C hC => ?_
  rcases le_total C.vars.card w with narrow | hwide
  · exact hx C (List.mem_filter.2 ⟨hC, decide_eq_true narrow⟩)
  · exact by_contra fun fails => h ⟨C, mem_filter.2 ⟨List.mem_toFinset.2 hC, hwide⟩, fails⟩

end Bazzi

/-- **Bazzi's theorem,** with powers of two: `441 s²`-wise independence fools `2ˢ` clauses to within `1 / 2ˢ`. -/
theorem bazzi_two_pow {V : Type} [Finite V] {μ : Law (V → Bool)} {k s : ℕ} (hμ : μ.KWiseUniform k) (hs : 1 ≤ s)
    (hk : 441 * s ^ 2 ≤ k) {Φ : CNF V} (size : Φ.length ≤ 2 ^ s) :
    |μ.pr Φ.Holds - (unif (V → Bool)).pr Φ.Holds| ≤ 1 / 2 ^ s := by
  classical
  have := Fintype.ofFinite V
  let Ψ : CNF V := Φ.filter fun C => C.vars.card ≤ 2 * s + 1
  have sizeΦ : (Φ.length : ℝ) ≤ 2 ^ s := by exact_mod_cast size
  have sizeΨ : (Ψ.length : ℝ) ≤ 2 ^ s := by exact_mod_cast (List.length_filter_le _ _).trans size
  have narrow : |μ.pr Ψ.Holds - (unif (V → Bool)).pr Ψ.Holds| ≤ 1 / 2 ^ s / 2 :=
    calc _ ≤ (Ψ.length : ℝ) ^ 3 * (2 / 2 ^ (4 * s + 2)) :=
          Bazzi.fools_narrow (w := 2 * s + 1) hμ (by nlinarith) (by omega) fun C hC => by simpa using (List.mem_filter.1 hC).2
      _ ≤ (2 ^ s) ^ 3 * (2 / 2 ^ (4 * s + 2)) := by gcongr
      _ = _ := by field_simp; ring
  have wide : (Φ.length : ℝ) * (1 / 2 ^ (2 * s + 1)) ≤ 1 / 2 ^ s / 2 :=
    calc _ ≤ (2 : ℝ) ^ s * (1 / 2 ^ (2 * s + 1)) := by gcongr
      _ = _ := by field_simp; ring
  have drop {ν : Law (V → Bool)} (hν : ν.KWiseUniform k) :
      ν.pr Φ.Holds ≤ ν.pr Ψ.Holds ∧ ν.pr Ψ.Holds ≤ ν.pr Φ.Holds + 1 / 2 ^ s / 2 :=
    ⟨ν.pr_mono fun x hx C hC => hx C (List.mem_filter.1 hC).1,
      (Bazzi.pr_narrow_le hν (w := 2 * s + 1) (by nlinarith) Φ).trans (add_le_add le_rfl wide)⟩
  obtain ⟨h₁, h₂⟩ := drop hμ
  obtain ⟨h₃, h₄⟩ := drop (Law.kWiseUniform_unif k)
  rw [abs_le] at narrow ⊢
  constructor <;> linarith [narrow.1, narrow.2]

/-- **Bazzi's theorem.** If the bits are uniform and `k`-wise independent, where `k ≥ 1764 log²(M/ε)`, then the probability that
they satisfy a CNF with at most `M` clauses is within `ε` of the probability for independent bits. -/
theorem bazzi {V : Type} [Finite V] {μ : Law (V → Bool)} {k : ℕ} {M ε : ℝ} (hμ : μ.KWiseUniform k) (hM : 1 ≤ M) (pos : 0 < ε)
    (half : ε ≤ 1 / 2) (hk : 1764 * Real.logb 2 (M / ε) ^ 2 ≤ k) {Φ : CNF V} (size : Φ.length ≤ M) :
    |μ.pr Φ.Holds - (unif (V → Bool)).pr Φ.Holds| ≤ ε := by
  have one : 1 ≤ Real.logb 2 (M / ε) := Real.one_le_logb one_lt_two ((le_div_iff₀ pos).2 (by linarith))
  have big := (div_le_iff₀ pos).1 (Real.le_pow_natCeil_logb one_lt_two (M / ε))
  have above := Nat.le_ceil (Real.logb 2 (M / ε))
  have below := Nat.ceil_lt_add_one (zero_le_one.trans one)
  generalize ⌈Real.logb 2 (M / ε)⌉₊ = s at big above below
  have hs : (0 : ℝ) < 2 ^ s := by positivity
  refine (bazzi_two_pow hμ (s := s) ?_ ?_ ?_).trans ((div_le_iff₀ hs).2 (by linarith))
  · exact_mod_cast one.trans above
  · have : (s : ℝ) ^ 2 ≤ (2 * Real.logb 2 (M / ε)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    exact_mod_cast (by linarith : (441 : ℝ) * s ^ 2 ≤ k)
  · exact_mod_cast (by nlinarith : (Φ.length : ℝ) ≤ 2 ^ s)

end ProofSystems
