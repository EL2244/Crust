import CircuitMinimization.Sums.FromGenerator
import CircuitMinimization.Sums.LocalSums
import CircuitMinimization.Sums.Parameters
import ThreeXors.Background.Translation.SolvingHintProblem

/-! # A solver for the hint problem computes sums

This is Theorem 11.3. The paper proves it by listing changes to a proof in our paper on block ciphers (note 000023). Here the argument is written anew
around one notion (Sums/Defs.lean), and only the algebra of the shares and some lemmas on solvers come from that paper's project.

To *plant* a function f is to write, without knowing z, a ciphertext that is an instance of the hint
problem with f z among its hidden bits, where the circuit of the instance may query an oracle.

1. The generator is a cipher (cipher), and a cipher gives garbling (garbling).
2. A polynomial of low degree has locks: two messages, of which a value of the polynomial selects one (lock).
3. The sum of 2^ρ bits can be recovered from far fewer words that each depend on one bit (local_sum).
4. So a sum of 2^ρ values of a polynomial can be planted with few queries to it (plant_step), and plantings compose (plant_comp).
5. After v/ρ steps the queries go to a small circuit, and the solver finds what is planted (Planting.hasCirc, solver_sums).

A step multiplies the queries by 2^O(Δ₁ Δ₀²), and the solver tolerates 2^Ω(u) of them. With ρ = Ω(u) variables in each step, that allows
about u²/(Δ₁ Δ₀²) variables. -/

noncomputable section
namespace CircuitMinimization
open Pke Sums

/-- The theorem for a cipher and a given size ρ of the groups. Kdm.Gen' says that decryption of short messages has a randomized
encoding of degree three and size E. -/
theorem Sums.sums_in_groups : ∃ a b, 0 < a ∧ 0 < b ∧ ∀ (C : Cipher) {E Δ₀ Δ₁ ρ v n Z : ℕ}, Kdm.Gen' C.lam C.S C.ε E →
    C.lam ≤ 2 ^ Δ₀ → 0 < Δ₀ → Δ₀ ≤ Δ₁ → C.t ≤ 2 ^ Δ₁ → E ≤ 2 ^ Δ₁ → ρ ≤ C.lam → v ≤ ρ ^ 2 → b * (Δ₁ * Δ₀ ^ 2) * (v / ρ + 1) ≤ ρ →
    Notions.HintSolved n (n ^ 3) Z → (2 ^ ρ) ^ a ≤ n → n ≤ Z → Z ^ 15 ≤ C.S → (Z ^ 15 : ℕ) * C.ε ≤ 1 →
    Notions.SumsEasy v (2 ^ Δ₀) (· ≤ 2 ^ ρ) (Z ^ 20) := by
  obtain ⟨c₁, local_sum⟩ := local_sum
  obtain ⟨c₂, e, solver_sums⟩ := solver_sums
  refine ⟨(c₁ + 12) * c₂ + 1, c₁ + 12 * e + 1, by omega, by omega, fun C {E Δ₀ Δ₁ ρ v n Z} encodable keys pos order t_le E_le ρ_le v_le
    budget solver room n_le secure negligible k T circuit out small low => ?_⟩
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  have Δ₁_pos : 0 < Δ₁ := by omega
  have δ_le : Δ₁ * Δ₀ ^ 2 ≤ ρ := ((Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))).trans budget
  have product : (Δ₁ + (Δ₀ + 2)) * (Δ₀ + 2) ≤ 12 * (Δ₁ * Δ₀ ^ 2) :=
    (Nat.mul_le_mul (by omega : _ ≤ 4 * Δ₁) (by nlinarith : _ ≤ 3 * Δ₀ ^ 2)).trans (le_of_eq (by ring))
  have ρ_pos : 0 < ρ := lt_of_lt_of_le (by positivity) δ_le
  have two : 2 ≤ 2 ^ ρ := pow (i := 1) ρ_pos
  have up {m : ℕ} (h : m ≤ (2 ^ ρ) ^ 12) : m ≤ (2 ^ ρ) ^ (c₁ + 12) := h.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have own : 2 ^ (c₁ * ρ) ≤ (2 ^ ρ) ^ (c₁ + 12) := by rw [pow_mul']; exact Nat.pow_le_pow_right (by omega) (by omega)
  -- Read the polynomial over a field that is larger than its degree, and cut its variables into groups.
  obtain ⟨K⟩ := exists_binField (h := Δ₀ + 2) (by omega)
  obtain ⟨i, one⟩ := K.exists_bit_one
  obtain ⟨P, degree, size, agrees⟩ := Kdm.exists_extension K circuit out (d := 2 ^ (Δ₀ + 2) - 1)
    (by have := Nat.two_pow_pos Δ₀; rw [pow_add]; omega)
  obtain ⟨D, _, _, offset, card, sum⟩ := exists_groups K (Fin k) v ρ_pos
  have sizes : T * (4 ^ (Δ₀ + 2) * (4 * (Δ₀ + 2))) ≤ (2 ^ ρ) ^ 12 ∧ k + v ≤ (2 ^ ρ) ^ 12 :=
    circuit_fits ρ_pos (((Nat.le_self_pow two_ne_zero Δ₀).trans (Nat.le_mul_of_pos_left _ Δ₁_pos)).trans δ_le) small v_le
  have easy := solver_sums (C := C) (AddMonoidHom.mk' (bit i) (LinearBits.bit_add i)) offset
    (q := 2 ^ ((c₁ + 12 * e + 1) * (Δ₁ * Δ₀ ^ 2)))
    (fun j => (local_sum C encodable keys order t_le E_le δ_le ρ_le (D j) (card j)).map (·.loosen own le_rfl le_rfl own))
    ((pow (Nat.mul_le_mul_left _ δ_le)).trans own) own (by omega) degree (size.mono (up sizes.1)) (up (by simpa using sizes.2))
    (up ((pow_le_pow_mul (mul_le_pow_add t_le le_rfl) _).trans (by rw [← pow_mul]; exact pow (by omega))))
    ((mul_le_pow_add le_rfl (pow_le_pow_mul (mul_le_pow_add (keys.trans (pow order)) le_rfl) _)).trans
      (pow (by nlinarith [Nat.mul_le_mul_left e product])))
    (pow (i := 1) (by positivity : 0 < _)) (up (by rw [← pow_mul]; exact (pow budget).trans (Nat.le_self_pow (by omega) _)))
    solver (by rw [← pow_mul]; exact (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)).trans room) n_le secure negligible
  have free : IsProj fun ξ : V k => Sum.elim (Kdm.embed K ξ) (0 : Fin v → K) := .sumElim (isProj_embed K) (.const _)
  refine hasCircuit_iff.2 ((IsProj.comp_circ (g := fun (b : F2) (_ : Unit) => b) (by fun_prop) (easy.comp_proj free)).congr fun ξ => ?_)
  rw [sum, ← agrees i one ξ]
  rfl

/-- **Theorem 11.3.** Given a generator, a solver for the hint problem with 2^u hidden bits computes the sum of a polynomial over
almost u² Boolean variables. The conclusion says that ξ ↦ ∑ P(ξ, d), summed over all d of v bits, has a circuit of size 2^(C L) whenever P
has degree at most 2^Δ₀ and an arithmetic circuit with at most 2^Δ₂ gates and variables ξ together. -/
theorem hints_compute_sums : ∃ C, 0 < C ∧ ∀ {u L v Δ₀ Δ₁ Δ₂ lam : ℕ}, Generator lam (2 ^ Δ₁) (C * L) →
    0 < u → u ≤ L → 0 < Δ₀ → Δ₀ ≤ Δ₁ → C * Δ₂ ≤ u → C * (u + v) * Δ₁ * Δ₀ ^ 2 ≤ u ^ 2 → 2 * C * L ≤ lam → lam ≤ 2 ^ Δ₀ →
    ¬Generic.HintIsHard u L → Notions.SumsEasy v (2 ^ Δ₀) (· ≤ 2 ^ Δ₂) (2 ^ (C * L)) := by
  obtain ⟨a, b, a_pos, b_pos, sums⟩ := sums_in_groups
  obtain ⟨C, hC⟩ : ∃ C, C = 100 * (a ^ 2 * b) := ⟨_, rfl⟩
  have large : 100 * a ≤ C := hC ▸ Nat.mul_le_mul_left _ ((Nat.le_self_pow two_ne_zero a).trans (Nat.le_mul_of_pos_right _ b_pos))
  refine ⟨C, by omega, fun {u L v Δ₀ Δ₁ Δ₂ lam} G u_pos u_le pos order small square long keys easy => ?_⟩
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  have level : 100 * L ≤ C * L := Nat.mul_le_mul_right _ (by omega)
  have within {j : ℕ} (h : j ≤ 100 := by decide) : (2 ^ L) ^ j ≤ 2 ^ (C * L) := by
    rw [← pow_mul']; exact pow ((Nat.mul_le_mul_right _ h).trans level)
  have Δ₁_pos : 0 < Δ₁ := by omega
  obtain ⟨ρ, ρ_pos, fraction, Δ₂_le, v_le, budget⟩ := exists_group_size (v := v) (δ := b * (25 * Δ₁ * Δ₀ ^ 2)) (Δ := Δ₂) a_pos u_pos
    (by positivity) (le_trans (le_of_eq (by rw [hC]; ring)) square) ((Nat.mul_le_mul_right _ (by omega)).trans small)
  have ρ_le : ρ ≤ u := (Nat.le_mul_of_pos_right _ a_pos).trans fraction
  have Δ₁_le : 25 * Δ₁ ≤ ρ := (((Nat.le_mul_of_pos_right _ (by positivity)).trans (Nat.le_mul_of_pos_left _ b_pos)).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))).trans budget
  rw [mul_assoc] at long
  have lam_le : lam ≤ 2 ^ Δ₁ := keys.trans (pow order)
  have big : 24 ≤ 2 ^ Δ₁ := by omega
  have two : 2 ≤ 2 ^ L := pow (i := 1) (by omega)
  have t_le : 2 ^ Δ₁ ≤ 2 ^ L := pow (by omega)
  have encodings := encodable G (S := (2 ^ L) ^ 15) (by omega) lam_le le_rfl (by omega)
    (le_trans (by monomial_bound two) (within (j := 30)))
  have all := sums (cipher G (S := (2 ^ L) ^ 15) within (by omega) (mul_two_pow_le long)) (Δ₁ := 25 * Δ₁) encodings
    keys pos (by omega) (by rw [pow_mul']; exact (by monomial_bound big : 2 ^ Δ₁ + lam + 1 ≤ (2 ^ Δ₁) ^ 25)) (pow_mul' ..).ge
    (by omega : ρ ≤ lam) v_le budget (LongLabels.hintSolved_back' (not_not.1 easy)) (by rw [← pow_mul]; exact pow fraction)
    (pow u_le) le_rfl (by
      show _ * (1 / 2 ^ (C * L) : ℝ) ≤ 1
      rw [mul_one_div, div_le_one (by positivity)]
      exact_mod_cast within (j := 15))
  intro k T circuit out fits low
  exact hasCircuit_iff.2 ((hasCircuit_iff.1 (all k T circuit out (le_trans fits (pow Δ₂_le)) low)).mono within)

end CircuitMinimization
