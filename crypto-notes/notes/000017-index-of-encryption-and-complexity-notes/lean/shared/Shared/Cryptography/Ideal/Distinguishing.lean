import Shared.Cryptography.Ideal.Simulation
import Shared.Probability.Basic

/-!
# Rules for indistinguishability by queries

Hybrids, reductions, and oracles that are identical until a bad query is asked.
-/

noncomputable section
namespace Cryptography

variable {Q R X Y Ω α : Type} {μ ν π : Law (Q → R)} {q q' c : ℕ} {ε δ : ℝ}

namespace QueryAlg

theorem advantage_nonneg (D : QueryAlg Q R Bool) (μ ν : Law (Q → R)) : 0 ≤ D.advantage μ ν := abs_nonneg _

theorem advantage_comm (D : QueryAlg Q R Bool) (μ ν : Law (Q → R)) : D.advantage μ ν = D.advantage ν μ :=
  abs_sub_comm _ _

theorem advantage_le_one (D : QueryAlg Q R Bool) (μ ν : Law (Q → R)) : D.advantage μ ν ≤ 1 :=
  abs_sub_le_iff.2 ⟨(sub_le_self _ (ν.pr_nonneg _)).trans (μ.pr_le_one _),
    (sub_le_self _ (μ.pr_nonneg _)).trans (ν.pr_le_one _)⟩

theorem advantage_triangle (D : QueryAlg Q R Bool) (μ ν π : Law (Q → R)) :
    D.advantage μ π ≤ D.advantage μ ν + D.advantage ν π := abs_sub_le _ _ _

/-- **Identical until bad.** Two oracles are drawn together, and the algorithm and the event may depend on the same coins.
Exchanging the oracles changes the probability by at most the chance of asking a query at which they differ. -/
theorem identical_until_bad (ρ : Law Ω) (O O' : Ω → Q → R) (A : Ω → QueryAlg Q R α) (E : Ω → α → Prop) :
    |(ρ.pr fun ω => E ω ((A ω).run (O ω))) - ρ.pr fun ω => E ω ((A ω).run (O' ω))| ≤
      ρ.pr fun ω => ∃ x ∈ (A ω).asked (O ω), O' ω x ≠ O ω x := by
  have same ω : (A ω).run (O' ω) = (A ω).run (O ω) ∨ ∃ x ∈ (A ω).asked (O ω), O' ω x ≠ O ω x :=
    or_iff_not_imp_right.2 fun h => run_congr (by simpa using h)
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  exact ⟨ρ.pr_le_add fun ω h => (same ω).imp_left fun e => by rwa [e],
    ρ.pr_le_add fun ω h => (same ω).imp_left fun e => by rwa [← e]⟩

theorem advantage_le_pr_differ (D : QueryAlg Q R Bool) (ρ : Law Ω) (O O' : Ω → Q → R) :
    D.advantage (ρ.map O) (ρ.map O') ≤ ρ.pr fun ω => ∃ x ∈ D.asked (O ω), O' ω x ≠ O ω x :=
  identical_until_bad ρ O O' (fun _ => D) fun _ b => b = true

end QueryAlg

namespace QueryIndist

theorem refl (μ : Law (Q → R)) : QueryIndist q 0 μ μ := fun _ _ => by simp [QueryAlg.advantage]

theorem of_one_le (h : 1 ≤ ε) : QueryIndist q ε μ ν := fun D _ => (D.advantage_le_one μ ν).trans h

theorem nonneg (h : QueryIndist q ε μ ν) : 0 ≤ ε := (abs_nonneg _).trans (h (.ret true) (QueryAlg.atMost_ret _))

theorem symm (h : QueryIndist q ε μ ν) : QueryIndist q ε ν μ := fun D hD => (D.advantage_comm ν μ).trans_le (h D hD)

theorem trans (h : QueryIndist q ε μ ν) (h' : QueryIndist q δ ν π) : QueryIndist q (ε + δ) μ π :=
  fun D hD => (D.advantage_triangle μ ν π).trans (add_le_add (h D hD) (h' D hD))

theorem mono (h : QueryIndist q ε μ ν) (hq : q' ≤ q) (hε : ε ≤ δ) : QueryIndist q' δ μ ν :=
  fun D hD => (h D (hD.mono hq)).trans hε

/-- The hybrid argument. -/
theorem chain {H : ℕ → Law (Q → R)} {n : ℕ} (h : ∀ i < n, QueryIndist q ε (H i) (H (i + 1))) :
    QueryIndist q (n * ε) (H 0) (H n) := by
  induction n with
  | zero => simpa using refl (H 0)
  | succ n ih =>
    rw [Nat.cast_succ, add_one_mul]
    exact (ih fun i hi => h i (Nat.lt_succ_of_lt hi)).trans (h n n.lt_succ_self)

/-- Anything that is computed with `q` queries has nearly the same distribution in both worlds. -/
theorem close (h : QueryIndist q ε μ ν) {f : (Q → R) → α} (hf : HasQueries f q) : Close ε (μ.map f) (ν.map f) := by
  classical
  intro E
  obtain ⟨D, hD, e⟩ := hf.map fun a => decide (E a)
  simpa [QueryAlg.advantage, e] using h D hD

theorem of_close (h : Close ε μ ν) : QueryIndist q ε μ ν := fun _ _ => h _

/-- A construction that answers each query with `c` queries keeps the two worlds indistinguishable. -/
theorem map (h : QueryIndist (q * c) ε μ ν) {C : (Q → R) → X → Y} (hC : ∀ x, HasQueries (C · x) c) :
    QueryIndist q ε (μ.map C) (ν.map C) :=
  fun _ hD => h.close (hD.hasQueries.comp hC) (· = true)

/-- The bound survives averaging over other coins. -/
theorem bind_ex (ρ : Law Ω) {μ ν : Ω → Law (Q → R)} {e : Ω → ℝ} (h : ∀ ω, QueryIndist q (e ω) (μ ω) (ν ω)) :
    QueryIndist q (ρ.ex e) (ρ.bind μ) (ρ.bind ν) :=
  fun D hD => ρ.abs_ex_sub_le fun ω => h ω D hD

theorem bind (ρ : Law Ω) {μ ν : Ω → Law (Q → R)} (h : ∀ ω, QueryIndist q ε (μ ω) (ν ω)) :
    QueryIndist q ε (ρ.bind μ) (ρ.bind ν) :=
  (bind_ex ρ h).mono le_rfl (ρ.ex_const ε).le

/-- Coins do not help the distinguisher. -/
theorem randomized (h : QueryIndist q ε μ ν) {D : Law (QueryAlg Q R Bool)} (hD : ∀ A ∈ D.support, A.AtMost q) :
    |(D.ex fun A => μ.pr (A.run · = true)) - D.ex fun A => ν.pr (A.run · = true)| ≤ ε := by
  rw [← Law.ex_sub]
  exact (D.abs_ex_le _).trans (D.ex_le_const_support fun A hA => h A (hD A hA))

end QueryIndist
end Cryptography
