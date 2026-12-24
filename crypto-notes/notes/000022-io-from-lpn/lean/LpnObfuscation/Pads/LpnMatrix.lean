import LpnObfuscation.Lpn.Samples
import LpnObfuscation.Pads.Pairs
import LpnObfuscation.Pads.Rank
import Shared.Cryptography.Noise.Circuits

/-! # The LPN matrix (Lemma 9.3 (a))

Use one list of equations for many secrets, and let each secret's answers fill one row. Before the noise is added, the
rank is at most the length of a secret. -/

noncomputable section
namespace LpnObfuscation
open Complexity Cryptography

variable {G : GateSet} {n D x L L' : ℕ} {μ : ℝ}

/-- Secrets times equations: each row has a secret, each column an equation, and the entries are their inner products. -/
def noiseless (n D : ℕ) : Law (Table n) :=
  (unif (Str n → Str D)).bind fun a => law fun σ : Row n → Str D => .of fun r ξ => a ξ ⬝ᵥ σ r

/-- Flips each entry of `F` with probability `μ`. -/
def addNoise (μ : ℝ) (F : Table n) : Law (Table n) := entrywise fun r ξ => (bernoulliBit μ).map (F r ξ + ·)

theorem rank_noiseless : ∀ F ∈ (noiseless n D).support, F.rank ≤ D := fun F hF => by
  obtain ⟨a, -, hF⟩ := Law.mem_support_bind.1 hF
  obtain ⟨σ, rfl⟩ := mem_support_law.1 hF
  exact (Matrix.rank_le_card_of_eq_sum .univ (fun i r => σ r i) (fun i ξ => a ξ i) fun r ξ => dotProduct_comm ..).trans (by simp)

theorem hasProbCirc_answers : HasProbCirc G (answers (D := D) μ (ι := Str n)) (2 ^ n * (2 * D + 1)) := by
  have entry (σ : Str D) (ξ : Str n) (e : F2) : HasCirc (fun a : Str n → Str D => a ξ ⬝ᵥ σ + e) (2 * D + 1) :=
    (HasCirc.op (t := 0) (· + ·) (ringCirc_F2.dotProduct (s := 0) (t := 0) (IsProj.apply ξ).hasCirc (IsProj.const σ).hasCirc)
      (IsProj.const e).hasCirc).mono (by simp)
  exact .advice _ fun σ => (HasProbCirc.pi fun ξ => .of_coins (bernoulliBit μ) fun e => (entry σ ξ e).with).mono (by simp)

/-- The LPN matrix is pseudorandom, by a hybrid argument over its rows. -/
theorem LpnHardWith.matrix (h : LpnHardWith G D (2 ^ n) μ L') (hD : D ≤ 2 ^ x) (level : L + 3 * n + x + 2 ≤ L') :
    LooksUniform G L ((noiseless n D).bind (addNoise μ)) := by
  have one : LooksUniform G L' (LpnObfuscation.samples D μ (Str n)) := h.samples (Str n) (by simp)
  rw [LooksUniform, unif_prod] at one
  have rows : Fintype.card (Row n) = 2 ^ (2 * n) := by simp [two_mul, pow_add]
  have all := indist_copies (S := 2 ^ L) (Row n) one hasProbCirc_answers (.const _) <|
    calc 2 ^ L + Fintype.card (Row n) * (2 ^ n * (2 * D + 1))
        ≤ 2 ^ L * 2 ^ (3 * n + x) + 2 ^ L * (2 ^ (2 * n) * (2 ^ n * (3 * 2 ^ x))) :=
          add_le_add (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) <|
            le_trans (by have := Nat.two_pow_pos x; rw [rows]; gcongr; omega) (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos L))
      _ = 2 ^ (L + 3 * n + x + 2) := by ring
      _ ≤ 2 ^ L' := two_pow_le level
  have real : (noiseless n D).bind (addNoise μ) = (unif (Str n → Str D)).bind fun a => (answers μ a).iid (Row n) := by
    simp only [answers, Law.iid, Law.pi_bind, ← unif_pi]
    rfl
  rw [Law.bind_const, ← unif_fun] at all
  rw [real]
  exact all.mono le_rfl (mul_inv_two_pow_le rows.le (by omega))

/-- **Lemma 9.3 (a).** The LPN matrix is a matrix of rank `D` plus errors of rate `μ`. -/
theorem pair_of_lpn (h : LpnHardWith G D (2 ^ n) μ L') (h₀ : 0 ≤ μ) (h₁ : μ ≤ 1) (hD : D ≤ 2 ^ x)
    (level : L + 3 * n + x + 2 ≤ L') : HasPair G n D μ (2 ^ L) (1 / 2 ^ L) := by
  refine .intro (noiseless n D) id _ rank_noiseless (fun ξ Y => ?_) (h.matrix hD level)
  simp [Law.pr_eq, ex_bernoulliBit h₀ h₁]

end LpnObfuscation
