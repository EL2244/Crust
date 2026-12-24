import CostOfPrivacy.ThreeParties.Triangles
import CostOfPrivacy.ThreeParties.Densities
import Shared.Probability.Entropy.Shannon

/-!
# The quantity Δ, and what it says about entropy

We run the protocol on uniform inputs. The mean of Δ is the dual total correlation of the three transcripts. This
file is the deduction of Theorem 9.2 from Proposition 9.4: if Δ is seldom below about `2 n`, then Carol's edge has
about `4 n` bits of entropy, and the other two have about `5 n`. The inequalities hold for each execution, before
any mean is taken.
-/

noncomputable section

namespace CostOfPrivacy.ThreeParties.System

open Finset Real

variable {n : ℕ} {V : Type} {f : Fn 2 n} (S : System f V)

/-- The inputs and the three transcripts. -/
abbrev Outcome (n : ℕ) (V : Type) := Inputs 2 n × (Fin 3 → V)

/-- Their distribution on uniform inputs, the paper's `P`. -/
def P : Law (Outcome n V) := (unif _).bind fun x => (S.run x).map (x, ·)

/-- The entropy of a function of the transcripts. -/
def H {α : Type} (W : (Fin 3 → V) → α) : ℝ := (S.P.map fun ω => W ω.2).entropy

/-- The surprise of the transcripts in `I`. -/
abbrev h (I : Finset (Fin 3)) (ω : Outcome n V) : ℝ := surprise S.P Prod.snd I ω

/-- The logarithm of `P(a, b, c)² / (P(a, b) P(a, c) P(b, c))` (equation 9.2). -/
def Δ (ω : Outcome n V) : ℝ := ∑ i, S.h {i}ᶜ ω - 2 * S.h univ ω

/-- The information density between the two transcripts that party `i` sees. -/
def info (i : Fin 3) (ω : Outcome n V) : ℝ := density S.P Prod.snd {i + 1} {i + 2} ω

/-- The same, given the third transcript. -/
def condInfo (i : Fin 3) (ω : Outcome n V) : ℝ := density S.P Prod.snd {i + 1}ᶜ {i + 2}ᶜ ω

variable {ω : Outcome n V}

theorem mem_support_run (hω : ω ∈ S.P.support) : ω.2 ∈ (S.run ω.1).support := by
  obtain ⟨x, -, hx⟩ := Law.mem_support_bind.1 hω
  obtain ⟨v, hv, rfl⟩ := Law.mem_support_map.1 hx
  exact hv

theorem info_eq (i : Fin 3) (ω : Outcome n V) : S.info i ω = S.h {i + 1} ω + S.h {i + 2} ω - S.h {i}ᶜ ω := by
  have : ∀ i : Fin 3, ({i + 1} ∪ {i + 2} : Finset _) = {i}ᶜ ∧ ({i + 1} ∩ {i + 2} : Finset _) = ∅ := by decide
  rw [info, density, (this i).1, (this i).2, surprise_empty, sub_zero]

theorem condInfo_eq (i : Fin 3) (ω : Outcome n V) :
    S.condInfo i ω = S.h {i + 1}ᶜ ω + S.h {i + 2}ᶜ ω - S.h univ ω - S.h {i} ω := by
  have : ∀ i : Fin 3, ({i + 1}ᶜ ∪ {i + 2}ᶜ : Finset _) = univ ∧ ({i + 1}ᶜ ∩ {i + 2}ᶜ : Finset _) = {i} := by decide
  rw [condInfo, density, (this i).1, (this i).2]

/-- Equation 9.4. -/
theorem Δ_eq_chain (i : Fin 3) (ω : Outcome n V) :
    S.Δ ω = S.info i ω + S.condInfo (i + 1) ω + S.condInfo (i + 2) ω := by
  rw [Δ, Fin.sum_univ_three, info_eq, condInfo_eq, condInfo_eq]
  match i with | 0 | 1 | 2 => simp only [Fin.reduceAdd]; ring

/-- Equation 9.5. -/
theorem Δ_add_sum_info (ω : Outcome n V) : S.Δ ω + ∑ i, S.info i ω = 2 * (∑ j, S.h {j} ω - S.h univ ω) := by
  simp only [Δ, Fin.sum_univ_three, info_eq, Fin.reduceAdd]; ring

/-- If the transcripts in `I` leave `a` bits of the input hidden, the input adds `a` bits to their surprise. -/
theorem pr_and_input_le (hω : ω ∈ S.P.support) {I : Finset (Fin 3)} {a : ℝ} (spread : Spread (2 ^ a) (S.chance I ω.2)) :
    (S.P.pr fun ω' => (∀ j ∈ I, ω'.2 j = ω.2 j) ∧ ω'.1 = ω.1) ≤ 2 ^ (-S.h I ω - a) := by
  rw [rpow_sub two_pos, two_rpow_neg_surprise _ hω, le_div_iff₀ (by positivity), mul_comm]
  refine Spread.pr_le (run := fun x => (S.run x).map (x, ·)) (E := fun ω' => ∀ j ∈ I, ω'.2 j = ω.2 j) spread
    (input := Prod.fst) (fun x _ mem => ?_) ω.1
  obtain ⟨_, -, rfl⟩ := Law.mem_support_map.1 mem
  rfl

/-- So do the remaining transcripts, since all three determine the input. -/
theorem h_add_le (hf : Nondegenerate f) (hω : ω ∈ S.P.support) {I : Finset (Fin 3)} {a : ℝ}
    (spread : Spread (2 ^ a) (S.chance I ω.2)) : S.h I ω + a ≤ S.h univ ω := by
  have : (2 : ℝ) ^ (-S.h univ ω) ≤ 2 ^ (-S.h I ω - a) := by
    rw [two_rpow_neg_surprise _ hω]
    refine (S.P.pr_mono_support fun ω' hω' same => ?_).trans (S.pr_and_input_le hω spread)
    have same : ω'.2 = ω.2 := funext fun j => same j (mem_univ j)
    exact ⟨fun j _ => congrFun same j, S.input_eq hf (S.mem_support_run hω) (same ▸ S.mem_support_run hω')⟩
  linarith [(rpow_le_rpow_left_iff one_lt_two).1 this]

theorem H_edge (i : Fin 3) : S.H (edge i) = S.P.ex (S.h {i}ᶜ) := by
  simp only [H, Law.entropy_map_eq_ex, edge_eq_iff]; rfl

/-- Each edge has the entropy of Δ, plus the input bits that the other two parties must not learn. -/
theorem ex_Δ_add_le_H (hf : Nondegenerate f) (hb : Balanced f) :
    S.P.ex S.Δ + 3 * n - 6 ≤ S.H (edge 0) ∧ S.P.ex S.Δ + 3 * n - 6 ≤ S.H (edge 1) ∧
      S.P.ex S.Δ + 2 * n - 4 ≤ S.H (edge 2) := by
  have hidden {i a} (spread : ∀ v, Spread (2 ^ a) (S.chance {i}ᶜ v)) : S.H (edge i) + a ≤ S.P.ex (S.h univ) := by
    rw [H_edge, ← S.P.ex_const a, ← Law.ex_add]
    exact S.P.ex_mono_support fun ω hω => S.h_add_le hf hω (spread _)
  have mean : S.P.ex S.Δ = ∑ i, S.H (edge i) - 2 * S.P.ex (S.h univ) := by
    simp only [H_edge, ← Law.ex_sum, ← Law.ex_const_mul, ← Law.ex_sub]; rfl
  rw [Fin.sum_univ_three] at mean
  have alice := hidden fun _ => S.spread_edge hb 0
  have bob := hidden fun _ => S.spread_edge hb 1
  have carol := hidden fun _ => S.spread_carol hb
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The negative values of Δ take at most 3 from its mean. -/
theorem le_ex_Δ (c : ℝ) : (1 - S.P.pr (S.Δ · ≤ c)) * c - 3 ≤ S.P.ex S.Δ := by
  have le (y : ℝ) : y ≤ 2 ^ y ∧ (0 : ℝ) ≤ 2 ^ y :=
    ⟨by simpa using logb_two_le_self (x := 2 ^ y) (by positivity), by positivity⟩
  have pointwise (ω) : (if S.Δ ω ≤ c then 0 else c) ≤
      S.Δ ω + 2 ^ (-S.info 0 ω) + 2 ^ (-S.condInfo 1 ω) + 2 ^ (-S.condInfo 2 ω) := by
    have chain : S.Δ ω = S.info 0 ω + S.condInfo 1 ω + S.condInfo 2 ω := S.Δ_eq_chain 0 ω
    have ⟨_, _⟩ := le (-S.info 0 ω)
    have ⟨_, _⟩ := le (-S.condInfo 1 ω)
    have ⟨_, _⟩ := le (-S.condInfo 2 ω)
    split_ifs <;> linarith
  have total := S.P.ex_mono pointwise
  simp only [Law.ex_ite, Law.ex_add] at total
  have plain : (S.P.ex fun ω => 2 ^ (-S.info 0 ω)) ≤ 1 := ex_two_rpow_neg_density_le _ _ _ _
  have given (i) : (S.P.ex fun ω => 2 ^ (-S.condInfo i ω)) ≤ 1 := ex_two_rpow_neg_density_le _ _ _ _
  linarith [given 1, given 2]

end CostOfPrivacy.ThreeParties.System
