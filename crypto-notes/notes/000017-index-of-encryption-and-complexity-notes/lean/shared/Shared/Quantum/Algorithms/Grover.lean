import Shared.Quantum.Algorithms.Amplification
import Shared.Quantum.Algorithms.Oracles
import Shared.Quantum.Algorithms.Composition
import Shared.Probability.Uniform

/-! # Amplifying a query algorithm, and Grover's search

The output `o` is a success if `good k o`, which can be checked in superposition with `c` queries. The algorithm is run
backwards as well, so one query must give the inverse of the oracle. That holds for the standard and the phase oracle. -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset Real
open scoped Kronecker
variable {K Q X Out : Type} [Fintype Q] [DecidableEq Q] [Fintype X] [DecidableEq X] [Fintype Out] [DecidableEq Out]
  {O : K → Op Q} {good : K → Out → Bool} {p : K → Law Out} {q c : ℕ}

section
variable (hO : ∀ k, IsUnitary (O k)) (inv : QueryImplements O (fun k => (O k)ᴴ) 1)
  (check : QueryImplements O (fun k => phaseOracle (good k)) c)
include hO inv check

/-- `n` rounds take the probability of success from sin² θ to sin² ((2n + 1)θ), and keep the proportions among the good outputs. -/
theorem QueryAlgorithm.exists_amplified (A : QueryAlgorithm Q Out) (n : ℕ) :
    ∃ B : QueryAlgorithm Q Out, B.queries = n * (2 * A.queries + c) + A.queries ∧
      ∀ k θ, A.prob (O k) (good k · = true) = sin θ ^ 2 → ∃ a : ℝ, a * sin θ = sin ((2 * n + 1) * θ) ∧
        ∀ F : Out → Prop, (∀ o, F o → good k o = true) → B.prob (O k) F = a ^ 2 * A.prob (O k) F := by
  have := A.nonempty_register
  have := A.start_isState.nonempty
  let U (k : K) := evolve (fun s => A.step s * O k ⊗ₖ (1 : Op A.Work)) A.queries
  have hU (k : K) : IsUnitary (U k) := isUnitary_evolve (fun s => (A.step_isUnitary s).mul ((hO k).kronecker isUnitary_one)) _
  have run : QueryImplements O U A.queries := (QueryImplements.evolve (U := fun k s => A.step s * O k ⊗ₖ (1 : Op A.Work))
    (fun s => ((QueryImplements.oracle O).kronecker_one A.Work).const_mul (A.step_isUnitary s)) A.queries).cast (by simp)
  have start : IsStarProjection (ketbra A.start A.start) :=
    .of_isHermitian (conjTranspose_ketbra _ _) (by rw [mul_ketbra, ketbra_mulVec, A.start_isState.braket_self, one_smul])
  have reflect : QueryImplements O (fun k => -flipSign (ketbra (U k *ᵥ A.start) (U k *ᵥ A.start))) (2 * A.queries) :=
    (((run.mul_const (isUnitary_flipSign start).neg).mul ((run.conjTranspose hO hU).substitute inv)).congr fun k => by
      rw [flipSign_ketbra_mulVec (hU k), Matrix.mul_neg, Matrix.neg_mul]).cast (by omega)
  have mark : QueryImplements O (fun k => flipSign (proj fun z => good k (A.output z) = true)) c :=
    (((QueryImplements.signs good A.output fun _ => true).substitute check).congr fun k => by
      simp only [flipSign_proj, Bool.true_and]).cast (mul_one c)
  obtain ⟨B, hB, e⟩ := (((reflect.mul mark).pow n).mul run).exists_algorithm A.start_isState A.output
  refine ⟨B, hB, fun k θ hθ => ?_⟩
  obtain ⟨a, scaled, ha⟩ := amplitude_amplification (isProjection_proj fun z => good k (A.output z) = true)
    ((hU k).isState_mulVec A.start_isState) ((outcomeProb_eq_normSq _ _).symm.trans hθ) n
  refine ⟨a, ha, fun F hF => ?_⟩
  have inside (ψ : Ket (Q × A.Work)) : outcomeProb (proj (fun z => good k (A.output z) = true) *ᵥ ψ) (fun z => F (A.output z)) =
      outcomeProb ψ fun z => F (A.output z) := sum_congr rfl fun z _ => by
    by_cases h : F (A.output z)
    · rw [proj_mulVec, ite_eq_left (hF _ h)]
    · rw [ite_eq_right h, ite_eq_right h]
  have := congrArg (outcomeProb · fun z => F (A.output z)) scaled
  simp only [outcomeProb_smul, inside, Complex.norm_real, Real.norm_eq_abs, sq_abs] at this
  rw [e, ← mulVec_mulVec]
  exact this

namespace HasQueryAlgorithm

theorem amplify (h : HasQueryAlgorithm O p q) (n : ℕ) : ∃ p' : K → Law Out, HasQueryAlgorithm O p' (n * (2 * q + c) + q) ∧
    ∀ k θ, (p k).pr (good k · = true) = sin θ ^ 2 → (p' k).pr (good k · = true) = sin ((2 * n + 1) * θ) ^ 2 := by
  obtain ⟨A, hA, e⟩ := h
  obtain ⟨B, hB, e'⟩ := A.exists_amplified hO inv check n
  refine ⟨_, (B.hasQueryAlgorithm hO).mono (hB.trans_le (Nat.add_le_add (Nat.mul_le_mul_left n (by omega)) hA)), fun k θ hθ => ?_⟩
  obtain ⟨a, ha, scaled⟩ := e' k θ ((e k _).trans hθ)
  rw [B.pr_law, scaled _ fun _ h => h, e, hθ, ← ha, mul_pow]

/-- Without knowing the probability of success, one can raise it from at least `1 / m²` to at least 1/4. -/
theorem amplify_unknown (h : HasQueryAlgorithm O p q) {m : ℕ} (hm : 0 < m) :
    ∃ p' : K → Law Out, HasQueryAlgorithm O p' (m * (2 * q + c)) ∧
      ∀ k, 1 ≤ (m : ℝ) ^ 2 * (p k).pr (good k · = true) → 1 / 4 ≤ (p' k).pr (good k · = true) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  choose p' algorithm success using h.amplify hO inv check
  refine ⟨fun k => (unif (Fin m)).bind fun n => p' n k, mix (f := fun k (n : Fin m) => p' n k) hO _ fun n _ => (algorithm n).mono ?_,
    fun k hk => ?_⟩
  · have := Nat.mul_le_mul_right (2 * q + c) (show n.1 + 1 ≤ m from n.2)
    rw [Nat.add_mul] at this; omega
  have root : sin (arcsin √((p k).pr (good k · = true))) = √((p k).pr (good k · = true)) :=
    sin_arcsin (le_trans (by norm_num) (sqrt_nonneg _)) ((sqrt_le_sqrt ((p k).pr_le_one _)).trans_eq sqrt_one)
  have average := le_sum_sin_odd_sq (m := m) (arcsin_le_pi_div_two √((p k).pr (good k · = true))) (arcsin_nonneg.2 (sqrt_nonneg _))
    (by rw [root, ← sqrt_sq m.cast_nonneg, ← sqrt_mul (sq_nonneg _)]; exact sqrt_one.ge.trans (sqrt_le_sqrt hk))
  simp only [← success _ k _ (by rw [root, sq_sqrt ((p k).pr_nonneg _)] :
    (p k).pr (good k · = true) = sin (arcsin √((p k).pr (good k · = true))) ^ 2)] at average
  rw [← Fin.sum_univ_eq_sum_range, sum_eq_card_mul_ex_unif, Fintype.card_fin] at average
  rw [Law.pr_bind]
  exact le_of_mul_le_mul_left (by linarith) (Nat.cast_pos.2 hm : (0 : ℝ) < m)

/-- If the probability of success is known to be `s`, then about `π / (4√s)` rounds raise it to 1. -/
theorem amplify_exact (h : HasQueryAlgorithm O p q) {s : ℝ} (hs : 0 < s) {n : ℕ} (hn : sin (π / (4 * n + 2)) ^ 2 ≤ s) :
    ∃ p' : K → Law Out, HasQueryAlgorithm O p' (n * (2 * q + c) + q) ∧
      ∀ k, (p k).pr (good k · = true) = s → (p' k).pr (good k · = true) = 1 := by
  have := h.nonempty_register
  -- A coin first lowers the probability to one that `n` rounds take exactly to 1.
  obtain ⟨μ, hμ⟩ : ∃ μ : Law Bool, μ.pr (· = true) = sin (π / (4 * n + 2)) ^ 2 / s := by
    have low : 0 ≤ sin (π / (4 * n + 2)) ^ 2 / s := by positivity
    have high := (div_le_one hs).2 hn
    generalize sin (π / (4 * n + 2)) ^ 2 / s = r at low high
    exact ⟨.ofFinset univ (fun b => if b then r else 1 - r) (fun b _ => by cases b <;> simpa) (by simp),
      by simp [Law.pr, Law.ofFinset]⟩
  have check' : QueryImplements O (fun k => phaseOracle fun z : Out × Bool => good k z.1 && z.2) c :=
    (((QueryImplements.signs good (fun z : (Out × Bool) × Bool => z.1.1) fun z => z.2 && z.1.2).substitute check).congr fun k => by
      simp only [phaseOracle, Bool.and_assoc, Bool.and_comm (good k _)]).cast (mul_one c)
  obtain ⟨p', algorithm, success⟩ := (h.prod hO (const (q := 0) μ)).amplify hO inv check' n
  refine ⟨_, algorithm.map Prod.fst, fun k hk => le_antisymm (Law.pr_le_one _ _) ?_⟩
  have sure := success k (π / (4 * n + 2)) (by
    simp only [Bool.and_eq_true]
    rw [Law.pr_prod_and (p k) μ (good k · = true) (· = true), hk, hμ]; field_simp)
  rw [show (2 * (n : ℝ) + 1) * (π / (4 * n + 2)) = π / 2 by
    rw [← mul_div_assoc, div_eq_iff (by positivity)]; ring, sin_pi_div_two, one_pow] at sure
  exact sure.ge.trans (Law.pr_mono (p' k) (E' := fun z => good k z.1 = true) fun _ hz => (Bool.and_eq_true_iff.1 hz).1)

end HasQueryAlgorithm
end

/-! ## Grover's search -/

variable (X) [Nonempty X]

/-- If a fraction sin² θ of the positions is marked, then `n` queries find one with probability sin² ((2n + 1)θ). -/
theorem grover_search (n : ℕ) : ∃ A : QueryAlgorithm (X × Bool) X, A.queries ≤ n ∧ ∀ (x : X → Bool) θ,
    (unif X).pr (x · = true) = sin θ ^ 2 → A.prob (phaseOracle x) (x · = true) = sin ((2 * n + 1) * θ) ^ 2 := by
  obtain ⟨p, ⟨A, hA, e⟩, h⟩ := (HasQueryAlgorithm.const (q := 0) (unif X)).amplify (good := fun x : X → Bool => x)
    isUnitary_phaseOracle (.phaseOracle_inverse fun x => x) (.oracle _) n
  exact ⟨A, by simpa using hA, fun x θ hθ => (e x _).trans (h x θ hθ)⟩

/-- If a fraction of at least `1 / m²` is marked, then `m` queries find a marked position with probability at least 1/4. -/
theorem grover_search_unknown {m : ℕ} (hm : 0 < m) : ∃ A : QueryAlgorithm (X × Bool) X, A.queries ≤ m ∧ ∀ x : X → Bool,
    1 ≤ (m : ℝ) ^ 2 * (unif X).pr (x · = true) → 1 / 4 ≤ A.prob (phaseOracle x) (x · = true) := by
  obtain ⟨p, ⟨A, hA, e⟩, h⟩ := (HasQueryAlgorithm.const (q := 0) (unif X)).amplify_unknown (good := fun x : X → Bool => x)
    isUnitary_phaseOracle (.phaseOracle_inverse fun x => x) (.oracle _) hm
  exact ⟨A, by simpa using hA, fun x hx => (h x hx).trans (e x _).ge⟩

end Shared.Quantum
