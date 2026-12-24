import BlockCiphers.SchemeSecurity.HintProblem.BlocksFromDealer
import BlockCiphers.ShortWitnesses.Summation.FieldSizesAlongStages
import CircuitMinimization.Sums.LocalSums.Iteration

/-! # Stopping the recursion early

In the reduction from sums to the hint problem, a sum of 2^ρ bits is replaced by a few sums of fewer bits, again and again.
Each such stage multiplies the number of queries by a power of the size of the generator. For k sums in a row it is enough
to go down to about 2^(ρ/k) bits, and the fields then stay so large that a secret polynomial in few variables is longer than
a key. If k and the length of a key divided by ρ are 2^O(l), then O(l²) stages suffice, however large ρ is. -/

noncomputable section
namespace LearningDnf.Equations
open Pke Pke.Kdm Finset CircuitMinimization.Sums

/-- The shares of one stage exist for any number n + 1 of variables, if the secret polynomial has three times as many bits
as a key. -/
theorem exists_block {lam s E n ν y : ℕ} {ε : ℝ} (gen : Gen' lam s ε E) (pos : 1 ≤ ν) (long : 3 * lam ≤ 2 ^ (n + 1) * ν)
    (short : 4 * (2 ^ (n + 1) * ν) ≤ lam ^ 3) (hlam : lam ≤ y) (hE : E ≤ y) {Y : ℕ} (hy : y ≤ Y) (points : 2 ^ ((n + 1) * ν) ≤ Y)
    (D : Type) [Fintype D] [Nonempty D] (few : Fintype.card D ≤ 2 ^ ((n + 1) * ν)) :
    ∃ B : Block lam D s ε, B.Small ((n + 1) * 2 ^ (n + 1) * 2 ^ (n * ν)) (2 ^ (2 * ν + 1)) (y ^ 6) (Y ^ 30) := by
  obtain ⟨g, positions, cells, letters, basics, circuit⟩ := exists_grid pos D few
  obtain ⟨sharing, linear⟩ := g.nonempty_sharing' D
  rw [← letters] at long short
  rw [pow_mul'] at basics circuit
  have large := gen.large.trans hlam
  have larger := large.trans hy
  have bits : Fintype.card (Idx (Key lam × Key lam)) = 2 * lam := by simp [card_idx, two_mul]
  obtain ⟨place⟩ : Nonempty ((g.Lt × F2) × Idx (Key lam × Key lam) ↪ Fin (lam ^ 4)) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    simp only [Fintype.card_prod, bits, ZMod.card, Fintype.card_fin]
    exact le_of_eq_of_le (by ring) (Nat.mul_le_mul_right lam short)
  obtain ⟨π, f, helped, encoding⟩ := gen.pads
  obtain ⟨Ω, _, _, P, -, secure⟩ := helped.restrict place.injective
  obtain ⟨code⟩ := encoding.nonempty_encoding
  have cube : Fintype.card g.Lt ≤ y ^ 3 := le_trans (by omega) (Nat.pow_le_pow_left hlam 3)
  refine ⟨block' g sharing f P code linear secure gen.small long, positions.le, by rw [← cells]; rfl, ?_,
    cube.trans (Nat.pow_le_pow_right (by omega) (by decide)), ?_, circuit.mono (Nat.pow_le_pow_left points _), fun q => ?_⟩
  · change Fintype.card g.Lt * Fintype.card (Idx (Key lam × Key lam) × Fin E) ≤ _
    rw [Fintype.card_prod, bits, Fintype.card_fin]
    monomial_bound large
  · change 2 * (y ^ 6 + 1) * (Fintype.card g.U + 1) * (lam + 1) ≤ _
    replace basics := basics.trans (Nat.pow_le_pow_left points _)
    replace hlam := hlam.trans hy
    monomial_bound larger
  · refine ((isProj_ofBits (R := Key lam × Key lam) id).comp_circ (HasCirc.pi_const fun k : Idx (Key lam × Key lam) =>
      code.dec_circ.comp_proj (f := fun (y : Idx (Key lam × Key lam) × Fin E → F2) e => y (k, e)) (by fun_prop))).mono ?_
    replace hlam := hlam.trans hy
    replace hE := hE.trans hy
    rw [bits]
    monomial_bound larger

/-- Stage r works over the field with 2^(ν r) elements. The numbers ν r fall by a factor 2^l in m l stages, and stay above
ρ/4^l. -/
theorem exists_fields {m l k ρ : ℕ} (pos : 1 ≤ m) (hm : m ≤ 7 * l) (k_pos : 0 < k) (hk : k ≤ 2 ^ l)
    (square : k * (l ^ 2 * 100) ≤ ρ) (cube : l ^ 3 ≤ ρ) :
    ∃ ν : ℕ → ℕ, ρ ≤ m * ν 0 ∧ k * (m * ν (m * l)) ≤ 20 * ρ ∧ ∑ r ∈ range (m * l), (2 * ν r + 1) ≤ 500 * ρ ∧
      ∀ r, ρ < 4 ^ l * ν r ∧ m * ν r ≤ 20 * ρ ∧ m * 2 ^ m * 2 ^ ((m - 1) * ν r) ≤ 2 ^ (m * ν (r + 1)) := by
  have l_pos : 0 < l := by omega
  have k_square : 2 * (k * (m * m)) ≤ ρ := calc
    _ ≤ 2 * (k * (7 * l * (7 * l))) := by gcongr
    _ ≤ ρ := by linarith [Nat.zero_le (k * l ^ 2)]
  have m_square : m * m ≤ k * (m * m) := Nat.le_mul_of_pos_left _ k_pos
  have m_le := Nat.le_mul_self m
  obtain ⟨ν₀, start, lower, upper⟩ : ∃ ν₀, 2 * m ≤ ν₀ ∧ ρ ≤ m * ν₀ ∧ m * ν₀ ≤ 2 * ρ := by
    have := Nat.div_add_mod ρ m
    have := Nat.mod_lt ρ pos
    refine ⟨ρ / m + 2 * m, Nat.le_add_left .., ?_⟩
    rw [mul_add, mul_left_comm]
    omega
  obtain ⟨w, below, above⟩ : ∃ w, 2 ^ l * 2 ^ l * w ≤ ρ ∧ ρ < 4 ^ l * (w + 1) :=
    ⟨ρ / 4 ^ l, by rw [← mul_pow]; exact Nat.mul_div_le .., Nat.lt_mul_div_succ _ (by positivity)⟩
  have floor {a : ℕ} (ha : a ≤ 2 ^ l) : a * (m * w) ≤ 7 * ρ := calc
    _ ≤ 2 ^ l * (7 * 2 ^ l * w) := by have := l.lt_two_pow_self; gcongr; omega
    _ ≤ _ := by linarith
  have halves (j : ℕ) : 2 ^ j * (nu m ν₀ (m * j) - 3 * m) ≤ ν₀ := by
    induction j with
    | zero => rw [pow_zero, one_mul]; exact Nat.sub_le ..
    | succ j ih => rw [pow_succ, mul_assoc]; exact (Nat.mul_le_mul_left _ (nu_halve pos start (m * j))).trans ih
  refine ⟨fun r => nu m ν₀ r + (w + 1), lower.trans (Nat.mul_le_mul_left _ (Nat.le_add_right ..)), ?_, ?_, fun r =>
    ⟨above.trans_le (Nat.mul_le_mul_left _ (Nat.le_add_left ..)), ?_, ?_⟩⟩
  · have last := (Nat.mul_le_mul_left m ((Nat.mul_le_mul_right _ hk).trans (halves l))).trans upper
    have split : nu m ν₀ (m * l) ≤ nu m ν₀ (m * l) - 3 * m + 3 * m := by omega
    generalize nu m ν₀ (m * l) - 3 * m = excess at last split
    linarith [Nat.mul_le_mul_left (k * m) split, floor hk, Nat.mul_le_mul_left k m_le, ρ.zero_le]
  · have stages : m * (m * l) ≤ 49 * ρ := calc
      _ ≤ 7 * l * (7 * l * l) := by gcongr
      _ ≤ _ := by linarith
    simp only [mul_add, sum_add_distrib, ← mul_sum, sum_const, card_range, smul_eq_mul]
    linarith [sum_nu_le pos start (m * l), floor l.lt_two_pow_self.le, Nat.le_mul_of_pos_left (m * l) pos, ρ.zero_le]
  · have falls : m * nu m ν₀ r ≤ m * ν₀ := Nat.mul_le_mul_left m (nu_antitone pos start r.zero_le)
    linarith [floor l.two_pow_pos, ρ.zero_le]
  · beta_reduce
    rw [mul_add (m - 1), mul_add m, pow_add, pow_add, ← mul_assoc]
    exact Nat.mul_le_mul (positions_le pos r) (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ (Nat.sub_le ..)))

/-- **A local sum in O(l²) stages.** The decoder reads 2^τ words, where k τ = O(ρ). -/
theorem local_sum_in_few_stages : ∃ c, ∀ (C : Cipher) {E k l Δ ρ : ℕ}, Gen' C.lam C.S C.ε E → 0 < l → 0 < k → k ≤ 2 ^ l →
    4 ^ l * ρ ≤ C.lam → C.lam ≤ 8 ^ l * ρ → C.t ≤ 2 ^ Δ → E ≤ 2 ^ Δ → 100 ≤ Δ → l ≤ Δ → k * (l ^ 2 * Δ) ≤ ρ →
    ∃ τ, τ * k ≤ c * ρ ∧ ∀ (D : Type) [Fintype D] [Nonempty D], Fintype.card D ≤ 2 ^ ρ →
      Nonempty (LocalSum C D (2 ^ (c * ρ)) (2 ^ τ) (c * ρ) (2 ^ (c * ρ))) := by
  obtain ⟨c, stages⟩ := stages
  refine ⟨600 * c + 600, fun C E k l Δ ρ gen l_pos k_pos hk long short ht hE hundred l_le budget => ?_⟩
  have up {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right two_pos h
  have one : l ^ 2 * Δ ≤ ρ := (Nat.le_mul_of_pos_left _ k_pos).trans budget
  have Δ_le : Δ ≤ ρ := (Nat.le_mul_of_pos_left _ (by positivity)).trans one
  obtain ⟨n, hn⟩ : ∃ n, n = 5 * l + 1 := ⟨_, rfl⟩
  obtain ⟨ν, first, last, addresses, each⟩ := exists_fields (m := n + 1) (ρ := ρ) (by omega) (by omega) k_pos hk
    (le_trans (by gcongr) budget) (le_trans (Nat.mul_le_mul_left (l ^ 2) l_le) one)
  have total : k * ((n + 1) * l * Δ) ≤ 7 * ρ := calc
    _ ≤ k * (7 * l * l * Δ) := by gcongr; omega
    _ ≤ _ := by linarith
  generalize hR : (n + 1) * l = R at last addresses total
  have few : ((Δ * 6 + 1) * R + (n + 1) * ν R) * k ≤ 69 * ρ := by
    linarith [Nat.le_mul_of_pos_right (k * R) (show 0 < Δ by omega)]
  have tables : (2 * (2 ^ Δ) ^ 6) ^ R * 2 ^ ((n + 1) * ν R) = 2 ^ ((Δ * 6 + 1) * R + (n + 1) * ν R) := by
    rw [← pow_mul, ← pow_succ', ← pow_mul, ← pow_add]
  refine ⟨_, few.trans (Nat.mul_le_mul_right _ (by omega)), fun D _ _ hD => ?_⟩
  have blocks (r) (D : Type) [Fintype D] [Nonempty D] (hD : Fintype.card D ≤ 2 ^ ((n + 1) * ν r)) : ∃ B : Block C.lam D C.S C.ε,
      B.Small (2 ^ ((n + 1) * ν (r + 1))) (2 ^ (2 * ν r + 1)) ((2 ^ Δ) ^ 6) (2 ^ (20 * ρ * 30)) := by
    obtain ⟨above, below, positions⟩ := each r
    have cube : 2 ^ (n + 1) = 4 * (8 ^ l * 4 ^ l) := by rw [hn, ← mul_pow, pow_succ, pow_succ, pow_mul]; ring
    have small : ν r ≤ 20 * ρ := (Nat.le_mul_of_pos_left _ n.succ_pos).trans below
    have enough : 3 * C.lam ≤ 2 ^ (n + 1) * ν r := calc
      _ ≤ 4 * (8 ^ l * (4 ^ l * ν r)) := Nat.mul_le_mul (by decide) (short.trans (Nat.mul_le_mul_left _ above.le))
      _ = _ := by rw [cube]; ring
    have fits : 4 * (2 ^ (n + 1) * ν r) ≤ C.lam ^ 3 := calc
      _ ≤ 4 * (4 * ((4 * 4) ^ l * 4 ^ l) * (20 * ρ)) := by rw [cube]; gcongr; decide
      _ = (4 ^ l) ^ 3 * (16 * 20 * ρ) := by rw [mul_pow]; ring
      _ ≤ (4 ^ l) ^ 3 * (ρ * ρ * ρ) := by gcongr <;> omega
      _ ≤ _ := le_of_eq_of_le (by ring) (Nat.pow_le_pow_left long 3)
    obtain ⟨B, hB⟩ := exists_block gen (Nat.pos_of_mul_pos_left (ρ.zero_le.trans_lt above)) enough fits (C.lam_le.trans ht) hE
      (Y := 2 ^ (20 * ρ)) (up (by omega)) (up below) D hD
    rw [← pow_mul 2 (20 * ρ)] at hB
    exact ⟨B, { hB with card_Θ := hB.card_Θ.trans positions }⟩
  obtain ⟨S⟩ := stages C (e := (2 ^ Δ) ^ 6) (y := 2 ^ (20 * ρ * 30)) (by positivity)
    (by rw [← pow_mul, ← pow_succ']; exact up (by omega)) (ht.trans (up (by omega))) R (fun r => 2 ^ ((n + 1) * ν r))
    (fun r => 2 * ν r + 1) (fun r _ => blocks r) (fun r _ => up ((each r).2.1.trans (by omega)))
    (tables.trans_le (up ((Nat.le_mul_of_pos_right _ k_pos).trans (by omega)))) (up (addresses.trans (by omega))) D
    (hD.trans (up first))
  have factor : 8 * (2 ^ Δ) ^ 6 + 1 ≤ (2 ^ Δ) ^ 7 := by
    have large := C.long_keys.trans (C.lam_le.trans ht)
    generalize 2 ^ Δ = y at large
    monomial_bound large
  refine ⟨S.loosen ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left factor R)).trans ?_) tables.le
    (addresses.trans (Nat.mul_le_mul_right _ (by omega)))
    ((C.lam_le.trans ht).trans_lt (Nat.pow_lt_pow_right one_lt_two (by linarith [Nat.zero_le (c * ρ)])))⟩
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
  exact up (by linarith [Nat.le_mul_of_pos_left (R * Δ) k_pos, ρ.zero_le])

end LearningDnf.Equations
