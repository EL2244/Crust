import SecretSBoxes.Exponents
import SecretSBoxes.Mac.Candidates
import SecretSBoxes.Mac.Uniqueness
import Shared.Probability.Duality.Weights

/-!
# One distribution of S-boxes that is hard for all circuits (Lemma 7.1)

The assumption lets the S-box depend on the attacker. If no distribution of S-boxes were hard for all attackers, then by
the minimax theorem a short list of attackers would contain a good one for each S-box. One circuit could run them all and
check their answers against the samples.
-/

set_option synthInstance.maxSize 4096
noncomputable section
namespace SecretSBoxes.Mac
open Complexity Filter
variable {n w M : ℕ}

/-- `M` points, each with its second word. -/
abbrev Examples (n w M : ℕ) : Type := Fin M → Point n w × Word w

/-- The probability that `C` finds `S` from examples, up to a constant word. It may also guess one word for free. -/
def finds (C : (guess : Word w) → Examples n w M → Table w) (S : SBox w) : ℝ :=
  (samples (secondWord S) M).pr fun examples => ∃ guess d, ∀ v, C guess examples v + d = S v

/-- Equation (8.1): circuits of size `Z` find an S-box drawn from `μ` with probability at most `5/8`. -/
def Hides (n M Z : ℕ) (μ : Law (SBox w)) : Prop :=
  ∀ C : Word w → Examples n w M → Table w, (∀ guess, HasCirc (C guess) Z) → μ.ex (finds C) ≤ 5 / 8

/-- Some distribution hides the S-box. -/
def SBoxIsHidden (n w M Z : ℕ) : Prop := ∃ μ : Law (SBox w), Hides n M Z μ

/-- If no distribution hides the S-box, then one of `32 w N` attackers finds any given S-box half the time. -/
theorem short_list_of_attackers {Z : ℕ} (large : 1 ≤ w) (exposed : ¬SBoxIsHidden n w M Z) :
    ∃ C : Fin (32 * (w * N w)) → Word w → Examples n w M → Table w,
      (∀ t guess, HasCirc (C t guess) Z) ∧ ∀ S, ∃ t, 1 / 2 ≤ finds (C t) S := by
  simp only [SBoxIsHidden, Hides, not_exists, not_forall, not_le] at exposed
  have few_keys : Real.log (Fintype.card (SBox w)) ≤ (w * N w : ℕ) := calc
    _ ≤ Real.log (2 ^ (w * N w)) :=
      Real.log_le_log (Nat.cast_pos.2 Fintype.card_pos) (by exact_mod_cast card_sbox_le w)
    _ ≤ _ := by
      rw [Real.log_pow]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith [Real.log_le_sub_one_of_pos two_pos])
  obtain ⟨C, small, good⟩ := minimax_sparse (fun C : Word w → Examples n w M → Table w => ∀ guess, HasCirc (C guess) Z)
    (fun S C => finds C S) (v := 5 / 8) (ε := 1 / 8) (N := 32 * (w * N w)) one_pos
    (fun _ _ _ => ⟨Law.pr_nonneg _ _, Law.pr_le_one _ _⟩)
    (fun μ => let ⟨C, small, wins⟩ := exposed μ; ⟨C, small, wins.le⟩) (by norm_num) (by rw [Nat.cast_mul 32]; norm_num1; linarith)
  refine ⟨C, small, fun S => ?_⟩
  have : Nonempty (Fin (32 * (w * N w))) := ⟨⟨0, by have := N_pos w; positivity⟩⟩
  refine (Finset.exists_le_of_sum_le (f := fun _ => 1 / 2) Finset.univ_nonempty (le_trans ?_ (good S))).imp fun _ => And.right
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- If each circuit fails on some S-box, then one distribution hides the S-box from all somewhat smaller circuits. -/
theorem sbox_is_hidden (n : ℕ) (ρ : ℝ) : Implies ρ (HardForSomeKey (n + 2)) (SBoxIsHidden n) := by
  obtain ⟨c, check⟩ := check_candidates (n + 2)
  have := PolyInN.floor_rpow ρ
  obtain ⟨loss, bound⟩ : PolyInN fun w => 32 * (w * N w) * N w * (1 + (⌊(N w : ℝ) ^ ρ⌋₊ + 1) * N w ^ c) := by poly_in_N
  refine ⟨loss, (eventually_ge_atTop 1).mono fun w large Z pos Z' room hard => by_contra fun exposed => ?_⟩
  replace room := (Nat.mul_le_mul_left Z (bound w large)).trans room
  beta_reduce at room
  generalize ⌊(N w : ℝ) ^ ρ⌋₊ = M at *
  obtain ⟨C, small, good⟩ := short_list_of_attackers large exposed
  have free : IsProj fun (data : Data (n + 2) w M) i => asExample (data i) :=
    .pi fun i => .prodMk (.prodMk (by fun_prop) (.cons (by fun_prop) (by fun_prop))) (by fun_prop)
  obtain ⟨A, size, fits⟩ := check w large M Z (_ × Word w) (fun p data => C p.1 p.2 fun i => asExample (data i))
    fun p => (small p.1 p.2).comp_proj free
  obtain ⟨S, fails⟩ := hard A <| size.mono <| le_trans (by
    rw [Fintype.card_prod, Fintype.card_fin, card_word, mul_left_comm Z, mul_add Z, mul_one]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ pos) _)) room
  obtain ⟨t, half⟩ := good S
  refine fails.not_ge (half.trans ?_)
  rw [finds, ← samples_as_examples, Law.pr_map, success, pr_samples, pr_samples]
  refine Law.pr_mono _ fun x ⟨guess, d, found⟩ => fits _ ⟨(t, guess), d, ?_⟩
  rw [funext found]
  exact ⟨S.bijective, fun _ => rfl⟩

end SecretSBoxes.Mac
