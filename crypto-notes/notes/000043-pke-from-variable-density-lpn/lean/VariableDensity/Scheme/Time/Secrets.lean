import Shared.Complexity.Math.Counting
import Shared.Complexity.WordRAM.Fast.Numbers
import Shared.Cryptography.Noise.FixedWeight
import Shared.Probability.Birthday
import Shared.Probability.Part
import VariableDensity.Scheme.Parameters
import VariableDensity.Scheme.Time.Rejection

/-!
# Drawing the noise and the secrets

The noise rate is a power of two, so fair coins give the noise exactly. For a secret of weight `h`, each position draws a
lot, and the positions with the `h` smallest lots get a 1. A tie may spoil the weight, and then the attempt is rejected. An
accepted secret is uniform by symmetry.
-/

noncomputable section
namespace VariableDensity.RAM
open Complexity Complexity.WordRAM Cryptography Finset Function

/-! ## The parameters and the noise -/

section
variable {α : Type} [Stored α] {T N : α → ℕ}

theorem h₀_eq_card (N : ℕ) : h₀ N = #{i : Fin N | ¬N ≤ i.val ^ 5} := by
  simp only [← h₀_le_iff]
  simp only [not_le, Fin.card_filter_val_lt, min_eq_right (h₀_le N)]

@[fast_rule] theorem fast_h₀ (h : Fast T N) (le : ∀ a, N a ≤ T a) : Fast T fun a => h₀ (N a) :=
  Fast.comp (T := fun N => N) (.congr (by fast) h₀_eq_card) h le

/-- Rounding up to a power of two. -/
@[fast_rule] theorem fast_two_pow_clog (h : Fast T N) : Fast T fun a => 2 ^ Nat.clog 2 (N a) := by
  have clog (n : ℕ) : Nat.clog 2 n = (2 * (n - 1) + 1).log2 := eq_of_forall_ge_iff fun c => by
    rw [Nat.clog_le_iff_le_pow one_lt_two, ← Nat.lt_succ_iff (n := c), Nat.log2_lt (Nat.succ_ne_zero _), Nat.pow_succ]
    have := Nat.two_pow_pos c
    omega
  simp only [clog]
  exact .two_pow (n := fun a => 2 * (N a - 1) + 1) (by fast) (by fast) fun _ => Nat.log2_self_le (Nat.succ_ne_zero _)

@[fast_rule] theorem samples_noise (h : Fast T N) (le : ∀ a, N a ≤ T a) : Samples T fun a => bernoulliBit (η₀ (N a)) := by
  have weight := fast_h₀ h le
  refine .congr (μ := fun a => (unif (Fin (2 ^ Nat.clog 2 (16 * h₀ (N a))))).map fun u => if u.val = 0 then (1 : F2) else 0)
    (by fast) fun a => ?_
  rw [Law.map_eq_bernoulliBit, η₀_eq]
  simp [pr_unif_eq]

end

/-! ## A secret of fixed weight -/

variable {N K h : ℕ}

/-- The positions that have fewer than `h` smaller lots. -/
def smallest (h : ℕ) (lots : Fin N → Fin K) : Str N := fun i => if #{j | lots j < lots i} < h then 1 else 0

theorem hammingNorm_smallest (le : h ≤ N) {lots : Fin N → Fin K} (distinct : Injective lots) :
    hammingNorm (smallest h lots) = h := by
  obtain ⟨rank, counts, -⟩ := exists_equivFin_key distinct
  calc _ = #{i : Fin _ | i < h} := card_equiv rank (by simp [smallest, counts])
    _ = h := by rw [Fin.card_filter_val_lt, Fintype.card_fin, min_eq_right le]

variable [NeZero K]

theorem pr_wrong_weight (le : h ≤ N) : ((law (smallest (N := N) (K := K) h)).pr fun v => ¬hammingNorm v = h) ≤ N ^ 2 / K :=
  calc _ ≤ (unif (Fin N → Fin K)).pr fun lots => ¬Injective lots := (unif _).pr_mono fun _ => mt (hammingNorm_smallest le)
    _ ≤ _ := by simpa using pr_not_injective (ι := Fin N) (α := Fin K)

/-- The lots treat all positions alike. -/
theorem law_smallest_perm (π : Equiv.Perm (Fin N)) :
    (law (smallest (N := N) (K := K) h)).map (· ∘ π) = law (smallest (N := N) (K := K) h) := by
  refine Eq.trans (law_congr fun lots => funext fun i => ?_) (law_comp (law_restrict π.injective) _)
  have same : #{j | lots (π j) < lots (π i)} = #{j | lots j < lots (π i)} := card_equiv π (by simp)
  simp only [smallest, comp_apply, same]

/-! ## All `N` secrets at once -/

/-- Candidates for the secrets of the `N` repetitions, from lots below `K`. -/
def candidates (N K h : ℕ) [NeZero K] : Law (Fin N → Str N) := Law.pi fun _ => law (smallest (K := K) h)

theorem candidates_likely (le : h ≤ N) (many : 2 * N ^ 3 ≤ K) :
    1 / 2 ≤ (candidates N K h).pr fun v => ∀ r, hammingNorm (v r) = h := by
  have rare := (candidates N K h).pr_exists_le_card_mul_const fun r =>
    (Law.pr_pi_apply _ r fun v => ¬hammingNorm v = h).trans_le (pr_wrong_weight le)
  have half : (N : ℝ) * (N ^ 2 / K) ≤ 1 / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.2 (NeZero.pos K))]
    linarith [show (2 * N ^ 3 : ℝ) ≤ K by exact_mod_cast many]
  simp only [← not_forall, Law.pr_not, Fintype.card_fin] at rare
  linarith

theorem candidates_cond (le : h ≤ N) (many : 2 * N ^ 3 ≤ K) :
    (candidates N K h).cond (fun v => ∀ r, hammingNorm (v r) = h) = (fixedWeight N h).iid (Fin N) := by
  have pos (r : Fin N) : 0 < (law (smallest (N := N) (K := K) h)).pr (hammingNorm · = h) :=
    one_half_pos.trans_le <| (candidates_likely le many).trans <| (Law.pr_mono _ fun _ all => all r).trans_eq
      (Law.pr_pi_apply (A := fun _ => Str N) _ r fun v => hammingNorm v = h)
  exact (Law.pi_cond pos).trans <| congrArg Law.pi <| funext fun r =>
    cond_weight_eq_fixedWeight (Noise.mass_eq_of_invariant law_smallest_perm) (pos r)

/-- The time of three nested loops of length `N`. -/
abbrev cubic (N : ℕ) : ℕ := N + N * N + N * (N * N)

theorem samples_secrets : SamplesByRejection cubic fun N => (fixedWeight N (h₀ N)).iid (Fin N) := by
  have many (N : ℕ) := Nat.le_pow_clog one_lt_two (2 * N ^ 3)
  refine .congr (.cond ?_ ?_ fun N => candidates_likely (h₀_le N) (many N))
    fun N => (candidates_cond (h₀_le N) (many N)).symm
  · unfold cubic candidates law smallest
    fast
  · unfold cubic hammingNorm
    fast

end VariableDensity.RAM
