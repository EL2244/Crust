import CircuitMinimization.Sums.FromGenerator
import CircuitMinimization.Sums.Parameters
import LearningDnf.Equations.FewStages
import LearningDnf.Equations.Polynomial
import ThreeXors.Background.Translation.SolvingHintProblem

/-! # A solver for the hint problem is remarkably good at exhaustive search

Brute force of size 2^u tries one pointer of u bits. With a solver for the hint problem, and a generator of size 2^Δ as a
tool, one can nest almost u/Δ such searches inside one another. The nesting is the subject of note 000075 on circuit
minimization, and we import it from there.

The paper uses two forms of this fact: sums of a polynomial for DNF formulas (Theorem 9.3), and cliques for juntas (Theorem
11.4), where only a constant factor may be lost. One theorem on equations in lookups serves for both. It is proved like the
second: pointers are unit vectors, and the recursion stops early. -/

noncomputable section
set_option synthInstance.maxSize 2048
namespace LearningDnf
open Pke Finset Equations CircuitMinimization.Sums
open CircuitMinimization (Generator)

/-- **The solver counts.** Let the pointers have ρ bits, and let the tool be a cipher of size 2^Δ. A sum over one pointer
multiplies the number of queries by 2^O(l² Δ + ρ/k). If k l² Δ ≤ ρ, then the k sums together fit into a hint problem with
2^O(ρ) secret bits. -/
theorem solver_counts : ∃ a, 0 < a ∧ ∀ (C : Cipher) {E k n l Δ ρ u Z : ℕ}, Kdm.Gen' C.lam C.S C.ε E →
    Notions.HintSolved (2 ^ u) ((2 ^ u) ^ 3) Z → k * (l ^ 2 * Δ) ≤ ρ → ρ * a ≤ u →
    0 < l → 0 < k → k ≤ 2 ^ l → n ≤ 2 ^ l → 100 * l ≤ Δ →
    4 ^ l * ρ ≤ C.lam → C.lam ≤ 8 ^ l * ρ → C.t ≤ 2 ^ Δ → E ≤ 2 ^ Δ →
    2 ^ u ≤ Z → Z ^ 15 ≤ C.S → (Z ^ 15 : ℕ) * C.ε ≤ 1 → CountingIsEasy k n ρ (Z ^ 20) := by
  obtain ⟨c, e, solver_sums⟩ := solver_sums
  obtain ⟨c₁, local_sum⟩ := local_sum_in_few_stages
  obtain ⟨c₂, hc₂⟩ : ∃ c₂, c₂ = c₁ + 7 * e + 20 := ⟨_, rfl⟩
  refine ⟨c₂ * c + 1, Nat.succ_pos _, ?_⟩
  intro C E k n l Δ ρ u Z shares solver budget room l_pos k_pos hk hn l_le long short ht hE large secure negligible
    I I' W D _ _ _ _ hI hI' hW hD
  rcases isEmpty_or_nonempty D with empty | _
  · have : IsEmpty (Fin k → D) := ⟨fun j => empty.false (j ⟨0, k_pos⟩)⟩
    exact (IsProj.const (0 : F2)).hasCirc.congr fun p => by simp [weightedCount]
  -- All sizes will be at most 2^(c₂ ρ).
  have up {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  have moderate : c₁ * ρ + 7 * (e * ρ) + 20 * ρ = c₂ * ρ := by rw [hc₂]; ring
  have power : (2 ^ ρ) ^ 20 ≤ 2 ^ (c₂ * ρ) := (pow_mul ..).ge.trans (up (by omega))
  have k_le : k ≤ ρ := (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by positivity) (by omega))).trans budget
  have Δ_le : Δ ≤ ρ := (Nat.le_mul_of_pos_left _ (by positivity)).trans ((Nat.le_mul_of_pos_left _ k_pos).trans budget)
  -- The count is a sum of values of a small polynomial, over a field with 2^h elements.
  obtain ⟨h, hh⟩ : ∃ h, h = l * 3 + 3 := ⟨_, rfl⟩
  obtain ⟨K⟩ := exists_binField (h := h) (by omega)
  have two : 2 ≤ 2 ^ ρ := up (i := 1) (by omega)
  have many : 2 ^ l ≤ 2 ^ ρ := up (by omega)
  obtain ⟨low, circuit⟩ := polynomial_is_cheap (K := K) two hk (hI.trans hn) (hI'.trans hn) many hW hD (up (by omega))
  have dimension := card_variable_le two (hk.trans many) (hI.trans (hn.trans many)) (hI'.trans (hn.trans many)) hW hD
  -- The sum over one pointer opens 2^τ ciphertexts, and each of them makes 2^O(Δ h) queries.
  obtain ⟨τ, few, sums⟩ := local_sum C shares l_pos k_pos hk long short ht hE (by omega) (by omega) budget
  have level : C.t * 2 ^ h ≤ 2 ^ (Δ + h) := mul_le_pow_add ht le_rfl
  have queries : (Δ + h) * h * k ≤ 7 * ρ := by
    have : 100 * (Δ + h) * h * k ≤ 106 * Δ * (6 * (l * l)) * k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by have := Nat.le_mul_self l; omega))
    linarith only [this, budget, ρ.zero_le]
  have one_sum := (Nat.le_mul_of_pos_right _ k_pos).trans queries
  -- So the solver sums the polynomial over all tuples of unit vectors, and one bit of this sum is the count.
  obtain ⟨i, bit_one⟩ := K.exists_bit_one
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 k_pos
  have sum := solver_sums (C := C) (k := k) (D := fun _ => D) (P := polynomial I I' W (k + 1) D) (y := 2 ^ (c₂ * ρ))
    (tables := 2 ^ τ) (a := c₁ * ρ) (q := 2 ^ (τ + (Δ + h) * (e * h) + 1))
    (AddMonoidHom.mk' (bit i) (LinearBits.bit_add i)) (unitVector K)
    (fun _ => (sums D hD).map (·.loosen (up (by omega)) le_rfl le_rfl (up (by omega))))
    (up ((Nat.le_mul_of_pos_right _ k_pos).trans (by omega))) (up (by omega)) (by omega)
    (low.mono (hh ▸ degree_le l)) (circuit.mono power) (dimension.trans power)
    ((pow_le_pow_mul level h).trans (up (by omega)))
    ((mul_le_pow_add le_rfl (pow_le_pow_mul ((Nat.mul_le_mul_right _ C.lam_le).trans level) _)).trans (up (Nat.le_succ _)))
    (up (i := 1) (by omega))
    ((pow_mul 2 _ (k + 1)).ge.trans (up (by linarith only [few, Nat.mul_le_mul_left e queries, k_le, moderate, ρ.zero_le])))
    solver ((pow_mul ..).ge.trans (up (by linarith only [room, ρ.zero_le]))) large secure negligible
  refine (sum.comp_proj isProj_start).congr fun p => Eq.trans ?_ (congrArg (bit i) (sum_polynomial (K := K) p).symm)
  rcases F2.eq_zero_or_one (weightedCount p) with count | count <;> simp [count, bit_one, bit_zero]

/-- **In place of Theorems 9.3 and 11.4.** Suppose that it is hard to count the solutions of systems of size n in k pointers of u/C
bits, and that a generator of size 2^Δ has keys of 4^l u bits, where k, n ≤ 2^l. If C k l² Δ ≤ u, then the hint problem with
2^u secret bits is hard. -/
theorem hint_of_counting : ∃ C, 0 < C ∧ ∀ {u L k n l Δ : ℕ}, Nonempty (Generator (4 ^ l * u) (2 ^ Δ) (C * L)) →
    ¬CountingIsEasy k n (u / C) (2 ^ (C * L)) → 0 < k → k ≤ 2 ^ l → n ≤ 2 ^ l → 0 < u → u ≤ L →
    2 * (C * L) ≤ 2 ^ l * u → 4 ^ l * u ≤ 2 ^ Δ → C * (k * (l ^ 2 * Δ)) ≤ u → Generic.HintIsHard u L := by
  obtain ⟨a, a_pos, counts⟩ := solver_counts
  refine ⟨100 * a, by omega, fun {u L k n l Δ} ⟨G⟩ hard k_pos hk hn u_pos u_le long short room solved => hard ?_⟩
  have up {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  have level : 100 * L ≤ 100 * a * L := by gcongr; omega
  have a_le : 2 * a ≤ 2 ^ l :=
    Nat.le_of_mul_le_mul_right (le_trans (by linarith only [Nat.mul_le_mul_left a u_le, Nat.zero_le (a * L)]) long) u_pos
  have key : 2 ^ l * u ≤ 4 ^ l * u := by gcongr; decide
  have l_pos : 0 < l := Nat.pos_of_ne_zero fun h => by rw [h] at a_le; omega
  have l_le : l ≤ Δ := (Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.le_mul_of_pos_right _ u_pos).trans (key.trans short))
  -- The solver can handle pointers of ρ = u/a bits.
  obtain ⟨ρ, budget, below, above, pointers⟩ :
      ∃ ρ, k * (l ^ 2 * (100 * Δ)) ≤ ρ ∧ ρ * a ≤ u ∧ u ≤ 2 * a * ρ ∧ u / (100 * a) ≤ ρ :=
    have budget : k * (l ^ 2 * (100 * Δ)) ≤ u / a := (Nat.le_div_iff_mul_le a_pos).2 (le_of_eq_of_le (by ring) room)
    have := l_pos.trans_le l_le
    ⟨u / a, budget, Nat.div_mul_le_self .., (lt_two_mul_mul_div (lt_of_lt_of_le (by positivity) budget)).le,
      Nat.div_le_div_left (by omega) a_pos⟩
  have ρ_le : ρ ≤ u := (Nat.le_mul_of_pos_right _ a_pos).trans below
  have Δ_le : 100 * Δ ≤ ρ :=
    (Nat.le_mul_of_pos_left _ (by positivity)).trans ((Nat.le_mul_of_pos_left _ k_pos).trans budget)
  -- The generator gives the cipher.
  let C := cipher G (S := (2 ^ L) ^ 15) (by rw [← pow_mul]; exact up (by omega)) (by omega) (mul_two_pow_le (long.trans key))
  have keys : C.lam = 4 ^ l * u := rfl
  have size : C.t ≤ 2 ^ (100 * Δ) :=
    le_trans (show 2 ^ Δ + 4 ^ l * u + 1 ≤ 2 ^ (Δ + 2) by rw [pow_add]; omega) (up (by omega))
  have shares : Kdm.Gen' C.lam C.S C.ε ((2 ^ Δ) ^ 25) := CircuitMinimization.Sums.encodable G (by omega) short le_rfl (by omega) <| calc
    ((2 ^ L) ^ 15 + 1) * (2 ^ Δ) ^ 14 ≤ 2 ^ (L * 15 + 1) * 2 ^ (Δ * 14) := by
      rw [← pow_mul, ← pow_mul]
      exact Nat.mul_le_mul_right _ (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _))
    _ ≤ _ := (pow_add ..).ge.trans (up (by omega))
  have negligible : ((2 ^ L) ^ 15 : ℕ) * (1 / 2 ^ (100 * a * L) : ℝ) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity), ← pow_mul]
    exact_mod_cast up (show L * 15 ≤ 100 * a * L by omega)
  have easy := counts C shares (LongLabels.hintSolved_back' solved) budget below l_pos k_pos hk hn (by omega)
    (Nat.mul_le_mul_left _ ρ_le)
    ((Nat.mul_le_mul_left _ (above.trans (Nat.mul_le_mul_right _ a_le))).trans_eq (by rw [← mul_assoc, ← mul_pow]; rfl))
    size (by rw [← pow_mul]; exact up (by omega)) (up u_le) le_rfl negligible
  exact easy.mono pointers ((pow_mul ..).ge.trans (up (by omega)))

end LearningDnf
