import WorstCaseLpn.Masks.Compile
import WorstCaseLpn.Masks.Stretching
import WorstCaseLpn.Votes

/-! # Stretching the seed into masks (Figure 2)

A chain of seeds comes first, and sums do the rest. At constant noise there is one round of sums, whose noise is later added
to the labels. At low noise the rounds can be repeated. This is the only place where the constructions for the two cases
differ. In both, a circuit of votes computes the masks, up to a few errors. -/

noncomputable section
namespace WorstCaseLpn
open Complexity Cryptography Filter

variable {P : SparseLPN} {β : ℝ} {a₀ a b : ℕ}

/-- **Constant noise (Lemma 8.2).** The masks are the right sides under the last seed of the chain. -/
theorem stretches_once (bias : P.HasBias β) (start : (a₀ + 2 : ℕ) < P.σ * a₀) (long : a₀ ≤ a) (rows : b < P.σ * a) (e : ℕ) :
    P.Stretches β a₀ a b e := fun _ =>
  (stretches_by_chain bias start long e).rightSides (bias.gives_hardMatrix rows)

/-- **Low noise (Lemma 9.1(a)).** One short seed gives any polynomial number of masks. -/
theorem stretches_repeatedly (low : P.LowNoise) (bias : P.HasBias β) (start : (a₀ + 2 : ℕ) < P.σ * a₀) (e : ℕ) :
    ∃ a, ∀ b, P.Stretches β a₀ a b e := by
  obtain ⟨a, large⟩ := eventually_atTop.1 ((eventually_ge_atTop a₀).and (low.rate_pow_le (e + 1)))
  have secrets (b : ℕ) (long : a ≤ b) : P.Stretches 1 a₀ a b e := by
    induction b, long using Nat.le_induction with
    | base => exact stretches_by_chain bias start (large a le_rfl).1 e
    | succ b long ih => exact ih.nextSecret (enough_rows start (large b long).1 (by omega)) (large b long).2
  exact ⟨a, fun b _ => (secrets (a + b) (by omega)).rightSides <|
    bias.gives_hardMatrix (enough_rows start (large (a + b) (by omega)).1 (by omega))⟩

/-- **The circuit for the masks (Section 8.2).** Up to a factor `T ^ c` that depends only on the lengths of the first seed
and of a label, shares of `T ^ n` bits need `T ^ n` masks, and a last seed of `T ^ a` bits takes `T ^ a` votes. -/
theorem gives_maskCircuit (a₀ l : ℕ) : ∃ c, ∀ {P : SparseLPN} {β a n}, P.Stretches β a₀ a (n + c) c → ∀ D : ℕ,
    P.Gives fun T S => ∀ length ≤ T ^ l, ∃ (I K : Type) (_ : Fintype I) (_ : Fintype K) (r : ℕ),
      Fintype.card I ≤ T ^ c ∧ Fintype.card K ≤ T ^ c ∧ 0 < r ∧ D * r ^ 2 * Real.log T ≤ Fintype.card K ∧
      HasMaskCircuit I K r (T ^ (a + c)) (T ^ n) (Fin length × K) β S (1 / 4) := by
  obtain ⟨c₀, code⟩ := exists_code a₀
  obtain ⟨c, enough⟩ : ∃ c, 2 * c₀ + l + a₀ + 2 ≤ c := ⟨_, le_rfl⟩
  refine ⟨c, fun {P β a n} masks D =>
    (masks (1 / 16) (by norm_num)).pay (fun T => T ^ (n + c) * (2 * T ^ a * (T ^ c₀ + T ^ (a + c)))) ?_⟩
  filter_upwards [code (D + n + 1), eventually_ge_atTop 32]
    with T ⟨I, K, _, _, r, compiles, inputs, voters, dissenters, many⟩ large S masks length short
  have : NeZero (T ^ n) := ⟨by positivity⟩
  have power {i j : ℕ} (le : i ≤ j) : T ^ i ≤ T ^ j := Nat.pow_le_pow_right (by omega) le
  have slots : Fintype.card (I × Fin length × K) ≤ T ^ (c₀ + (l + c₀)) := by
    simp only [Fintype.card_prod, Fintype.card_fin, pow_add]
    gcongr
  have room {i j : ℕ} (le : c₀ + (l + c₀) + i ≤ j) : Fintype.card (I × Fin length × K) * T ^ i ≤ T ^ j :=
    (Nat.mul_le_mul_right _ slots).trans (pow_add T _ i ▸ power le)
  refine ⟨I, K, inferInstance, inferInstance, r, inputs.trans (power (by omega)), voters.trans (power (by omega)), by omega,
    ?many_voters, masks.circuit compiles ?enough_votes ?enough_masks large ?rare_errors (power (by omega)) ?cost⟩
  case many_voters => exact le_trans (mul_le_mul_of_nonneg_right (by gcongr; omega) (Real.log_natCast_nonneg T)) many
  case enough_votes => rw [← pow_add, ← pow_add]; exact power (by omega)
  case enough_masks => rw [Fintype.card_fin]; exact room (by omega)
  case rare_errors =>
    have rare := Nat.cast_le (α := ℝ).2 (room (i := 2) (j := c) (by omega))
    have pos : (0 : ℝ) < T := Nat.cast_pos.2 (by omega)
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow] at rare
    rw [← mul_div_assoc, one_div_pow, div_le_div_iff₀ (pow_pos pos c) (pow_pos pos 2)]
    linarith [pow_pos pos c]
  case cost => rw [Fintype.card_fin]; gcongr

end WorstCaseLpn
