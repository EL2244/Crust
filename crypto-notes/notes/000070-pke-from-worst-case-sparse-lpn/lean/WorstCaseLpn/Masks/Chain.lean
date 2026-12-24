import WorstCaseLpn.Background.Costs
import WorstCaseLpn.HardMatrix
import WorstCaseLpn.Masks.Programs
import WorstCaseLpn.Masks.Recipes

/-! # A chain of seeds (Section 8.1)

Each seed encrypts a longer one. A bit of the last seed depends on very little of the chain: on `R` ciphertexts, on `k` bits
of the previous seed for each of them, and so on down to the first seed. We publish this small tree for each bit, in place
of the chain, so that one fixed program decrypts them all. Every link makes the seed `T` times as long. -/

noncomputable section
namespace WorstCaseLpn
open Complexity Cryptography Filter Shared

/-- `n` pseudorandom bits are encrypted under a seed of `n₀` bits. Each has a short public recipe, and one small program
decrypts it. -/
def HasChain (n₀ n size S : ℕ) (ε δ : ℝ) : Prop :=
  ∃ (D : Type) (_ : Bits D) (decrypt : D × Str n₀ → F2), len D ≤ size ∧ HasProgram decrypt size ∧
    Generates (fun (_ : Unit) w d => decrypt (d, w)) (Fin n) 1 S ε δ

variable {P : SparseLPN} {a₀ a k n₀ n n' size size' R S S' : ℕ} {β ε ε' δ δ' : ℝ}

theorem HasChain.mono (chain : HasChain n₀ n size S ε δ) (larger : size ≤ size') (weaker : ε ≤ ε') (more : δ ≤ δ') :
    HasChain n₀ n size' S ε' δ' :=
  let ⟨D, _, decrypt, short, program, generates⟩ := chain
  ⟨D, inferInstance, decrypt, short.trans larger, program.mono larger, generates.mono weaker more⟩

/-- The chain without links. The recipe for a bit of the seed is a unit vector. -/
theorem hasChain_self : HasChain n₀ n₀ (12 * n₀) S 0 0 := by
  refine ⟨Str n₀, inferInstance, fun p => p.1 ⬝ᵥ p.2, by simp only [len_fun, len_F2, Fintype.card_fin]; omega,
    hasProgram_dotProduct, Str n₀, unif _, id, fun _ => (), fun _ j => Pi.single j 1, id, .pure ((), fun j => Pi.single j 1),
    fun j => (Law.pr_eq_zero _ fun w => not_not.2 (single_one_dotProduct j w)).le, .of_eq ?_⟩
  simp only [noise_one, Law.map_pure, add_zero]
  rfl

/-- One more link. The program has a counter for the `R` copies and a partial sum for the current row, as in Lemma 8.2(b). -/
theorem HasChain.extend (chain : HasChain n₀ n size S' ε δ) (hard : HardMatrix k n (Fin n' × Fin R) β S' ε') (β0 : 0 ≤ β)
    (β1 : β ≤ 1) (paid : S + lookupCost k n (n' * R) size ≤ S') :
    HasChain n₀ n' (R * (R + 1) * ((k + 1) * 2 * (size + 1))) S (ε + ε') (R * (k * δ) + Real.exp (-(β ^ 2 * R / 2))) := by
  obtain ⟨D, _, decrypt, short, program, generates⟩ := chain
  have longer := (generates.rightSides (S := S) hard short (by simpa using paid)).encrypt β0 β1
  refine ⟨Fin R → F2 × (Fin k → D), inferInstance, fun p => majority fun j => (p.1 j).1 + ∑ t, decrypt ((p.1 j).2 t, p.2),
    ?_, .majority fun j => .add_sum ?_ fun t => (program.mono size.le_succ).comp_proj (by fun_prop), longer⟩
  · simp only [len_fun, len_prod, len_F2, Fintype.card_fin]
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_right R R.succ_pos)
      (by linarith [Nat.mul_le_mul_left k short, Nat.zero_le (k * size + k + size)])
  · exact .of_proj (by fun_prop) size.succ_pos

/-- If a seed of `T ^ a₀` bits has `T ^ 2` right sides for each bit, then so has every longer one. -/
theorem enough_rows {σ : ℝ} (start : (a₀ + 2 : ℕ) < σ * a₀) (long : a₀ ≤ a) {b : ℕ} (few : b ≤ a + 2) : b < σ * a := by
  refine (Nat.cast_le.2 few).trans_lt ?_
  push_cast at start ⊢
  have stretch : 1 < σ := lt_of_mul_lt_mul_right (by linarith) (Nat.cast_nonneg a₀)
  linarith [mul_le_mul_of_nonneg_left (Nat.cast_le.2 long : (a₀ : ℝ) ≤ a) (sub_nonneg.2 stretch.le)]

/-- **Lemma 8.2, up to the last seed,** for `d` links and `R T` repetitions. The links add their advantages, and they multiply
the size of the program and its error by powers of `log T`. -/
theorem gives_chain (bias : P.HasBias β) (start : (a₀ + 2 : ℕ) < P.σ * a₀) (R : ℕ → ℕ) (hR : PolylogBounded R) (d : ℕ) :
    ∃ p q, PolylogBounded p ∧ PolylogBounded q ∧ P.Gives fun T S =>
      HasChain (T ^ a₀) (T ^ (a₀ + d)) (p T * T ^ a₀) S (d / (Nat.log 2 T : ℝ) ^ 2) (q T * Real.exp (-(β ^ 2 * R T / 2))) := by
  induction d with
  | zero =>
    exact ⟨fun _ => 12, fun _ => 0, .const _, .const _, .of_eventually (.of_forall fun T S => by simpa using hasChain_self)⟩
  | succ d ih =>
    obtain ⟨p, q, hp, hq, chain⟩ := ih
    have hard := bias.gives_hardMatrix (enough_rows start (a₀.le_add_right d) le_rfl)
    refine ⟨fun T => R T * (R T + 1) * ((P.k + 1) * 2 * (p T + 1)), fun T => R T * (P.k * q T) + 1, by fun_prop, by fun_prop, ?_⟩
    refine (chain.and hard).pay (fun T => lookupCost P.k (T ^ (a₀ + d)) (T ^ (a₀ + (d + 1)) * R T) (p T * T ^ a₀)) ?_
      (by have := hp.polyBounded; have := hR.polyBounded; unfold lookupCost; fun_prop)
    filter_upwards [show ∀ᶠ T : ℕ in atTop, R T ≤ T by growth, eventually_gt_atTop 0] with T few pos S ⟨chain, hard⟩
    have rows : T ^ (a₀ + (d + 1)) * R T ≤ T ^ (a₀ + d + 2) := Nat.mul_le_mul_left _ few
    have longer := chain.extend (hard.rows (by simpa using rows)) bias.pos.le bias.le_one le_rfl
    have small : p T * T ^ a₀ + 1 ≤ (p T + 1) * T ^ a₀ := by linarith [Nat.one_le_pow a₀ T pos]
    exact longer.mono ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ small)).trans_eq (by ring))
      (le_of_eq (by push_cast; ring)) (le_of_eq (by push_cast; ring))

end WorstCaseLpn
