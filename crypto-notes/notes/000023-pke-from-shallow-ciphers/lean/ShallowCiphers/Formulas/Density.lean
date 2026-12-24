import ShallowCiphers.Formulas.Properties
import ShallowCiphers.Formulas.SmallBias

/-! # Raising the density of a property

The OR of a property with a suitable shift of itself is denser by a factor 5/4 and about twice as large. After 4J such
rounds a density of 2^-J has grown to 1/2 (Lemma 9.8). -/

noncomputable section
namespace ShallowCiphers
open Complexity Cryptography

variable {μ Z : ℕ}

/-- One round. -/
theorem exists_denser {A : Table μ → F2} (small : HasCirc A Z) : ∃ B : Table μ → F2,
    HasCirc B (2 * Z + 2) ∧ min (1 / 2) (5 / 4 * density A) ≤ density B ∧
      ∀ f, B f = 1 → ∃ s, HasDepth s (3 * μ.log2 + 8) ∧ A (f + s) = 1 := by
  obtain ⟨s, shallow, overlap⟩ := exists_shallow_shift (A · = 1)
  have either : ∀ p q : F2, p + q + p * q = 1 ↔ p = 1 ∨ q = 1 := by decide
  refine ⟨fun f => A f + A (f + s) + A f * A (f + s),
    (small.op (fun p q => p + q + p * q) (small.comp_add_const s)).mono (by omega), ?_, fun f accepted => ?_⟩
  · have shifted : (unif (Table μ)).pr (fun f => A (f + s) = 1) = (unif (Table μ)).pr (A · = 1) :=
      congrArg (·.pr (A · = 1)) (law_add_right s)
    have union := (unif (Table μ)).pr_or_add_pr_and (A · = 1) fun f => A (f + s) = 1
    have larger := (unif (Table μ)).pr_mono (E := (A · = 1)) (E' := fun f => A f = 1 ∨ A (f + s) = 1) fun _ => .inl
    simp only [density, either]
    rcases le_total ((unif (Table μ)).pr (A · = 1)) (1 / 2) with sparse | dense
    · have square := mul_le_mul_of_nonneg_left sparse ((unif (Table μ)).pr_nonneg (A · = 1))
      exact (min_le_right ..).trans (by linarith)
    · exact (min_le_left ..).trans (dense.trans larger)
  · rcases (either ..).1 accepted with here | there
    exacts [⟨0, .const 0, by rwa [add_zero]⟩, ⟨s, shallow, there⟩]

/-- After i rounds, every table that is accepted is within i shallow shifts of one that A accepts. -/
theorem exists_denser_iterate {A : Table μ → F2} (small : HasCirc A Z) (i : ℕ) : ∃ B : Table μ → F2,
    HasCirc B (2 ^ i * (Z + 2) - 2) ∧ min (1 / 2) ((5 / 4) ^ i * density A) ≤ density B ∧
      ∀ f, B f = 1 → ∃ s : Fin i → Table μ, (∀ l, HasDepth (s l) (3 * μ.log2 + 8)) ∧ A (f + ∑ l, s l) = 1 := by
  induction i with
  | zero =>
    exact ⟨A, small.mono (by omega), (min_le_right ..).trans (by simp), fun f accepted => ⟨nofun, nofun, by simpa⟩⟩
  | succ i ih =>
    obtain ⟨B, size, dense, near⟩ := ih
    obtain ⟨C, size', denser, near'⟩ := exists_denser size
    refine ⟨C, size'.mono ?_, le_trans (le_min (min_le_left ..) ?_) denser, fun f accepted => ?_⟩
    · have two : Z + 2 ≤ 2 ^ i * (Z + 2) := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos i)
      rw [pow_succ', mul_assoc]
      omega
    · rcases min_le_iff.1 dense with half | grown
      · exact (min_le_left ..).trans (by linarith)
      · exact (min_le_right ..).trans (by rw [pow_succ', mul_assoc]; linarith)
    · obtain ⟨first, shallow, accepted⟩ := near' f accepted
      obtain ⟨rest, shallow', accepted⟩ := near _ accepted
      exact ⟨Fin.cons first rest, Fin.cases (by simpa using shallow) (by simpa using shallow'),
        by simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, add_assoc] using accepted⟩

/-- **Lemma 9.8.** The density can be raised from 2^-J to 1/2, for a factor 2^O(J) in size and O(log J) in depth. -/
theorem PropertyExists.raise_density {e J : ℕ} (h : PropertyExists μ (e + J.log2 + 4) Z (1 / 2 ^ J))
    (deep : 3 * μ.log2 + 8 ≤ e) : PropertyExists μ e (2 ^ (4 * J) * (Z + 2)) (1 / 2) := by
  obtain ⟨A, small, dense, rejects⟩ := h
  obtain ⟨B, size, denser, near⟩ := exists_denser_iterate small (4 * J)
  refine ⟨B, size.mono (Nat.sub_le ..), le_trans (le_min le_rfl ?_) denser,
    fun f shallow => F2.ne_one_iff.1 fun accepted => ?_⟩
  · have gain : (2 : ℝ) ^ J ≤ (5 / 4) ^ (4 * J) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ zero_le_two (by norm_num) J
    have product := mul_le_mul gain dense (by positivity) (by positivity)
    rw [mul_one_div, div_self (by positivity)] at product
    linarith
  · obtain ⟨s, shifts, accepted⟩ := near f accepted
    have few : J < 2 ^ (J.log2 + 1) := Nat.lt_log2_self
    have total := HasDepth.sum (k := J.log2 + 3) (by rw [Fintype.card_fin, pow_add]; omega) fun l => (shifts l).mono deep
    have moved : HasDepth (f + ∑ l, s l) (e + J.log2 + 4) :=
      (HasDepth.gate (· + ·) (shallow.mono (Nat.le_add_right ..)) total).congr fun x => by simp [Finset.sum_apply]
    exact zero_ne_one ((rejects _ moved).symm.trans accepted)

end ShallowCiphers
