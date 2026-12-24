import ThreeXors.GeneralTheorem.Parameters.RowsAndQuadraticGenerator
import ThreeXors.GeneralTheorem.Parameters.TreeFitsCoordinates
import ThreeXors.GeneralTheorem.Parameters.WeakeningDepthAndSecurity
import ThreeXors.PublicKeys.CircuitFamilies.LayeredCircuitsOfReduction
import ThreeXors.PublicKeys.CircuitFamilies.NoiseSystemAndGenerator
import ThreeXors.PublicKeys.CompressingObfuscator.IndependentCopies

/-! # The construction at one scale

A form of Proposition 29.10 in which the objects only have to exist (`noise_system_circuits_at_scale`). It chooses the
numbers of Definition 29.3 and checks their inequalities. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 1024
namespace Pke.WeakPrfs.Lin
open Filter Notions Pke.Keys Pke.BiasedNoise Pke.IndependentFactors Pke.Split Pke.LookupMatrices

/-- For all large `j` and all large scales `z`, (Pads), (Shallow) and (Hint) at the level 24 L give a noise system and a
generator at the level L. The bias of the noise costs a factor 2^(P z) and compression saves 2^(ℓ z), where ℓ exceeds P
by any prescribed factor 14 `kk`. -/
theorem noise_system_circuits_at_scale : ∃ E, 0 < E ∧ ∀ kk x : ℕ, ∃ j₀, ∀ j ≥ j₀, ∀ g, 2 ≤ g → g ^ g ≤ 2 ^ j →
    ∃ P ℓ Y J z₀ : ℕ, 0 < Y ∧ 14 * kk * (P + 1) ≤ ℓ ∧ ∀ z ≥ z₀, ∀ L, J * z ≤ L →
      HasPads (2 ^ (E * j) * z) g (2 ^ j * z) (8 * (3 * L)) →
      HasWeakPrf (2 ^ (E * j) * z) (x * (j + 1) * z) (x * (j + 1)) (24 * L) →
      HintHardAt (Y * z) (24 * L) →
        HasBlockSystem (P * z) (2 * (2 ^ (E * j) * z)) (ℓ * z) (2 ^ L) (lv L) ∧
        ∃ (n c : ℕ) (G : V n → V n × F2),
          n + c ≤ 2 ^ (5 * (2 ^ (E * j) * z + 2)) ∧ Obf.ShallowStep n c (2 ^ L) (lv L) G := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  obtain ⟨k, c, _, hk, sys⟩ := noise_system_of_hard_data
  obtain ⟨K, k₀, y₀, laws⟩ := rows_and_generators_are_secure
  obtain ⟨k₁, y₁, circ⟩ := hard_circuit_pair_exists (Sig.R + 2) c
  obtain ⟨E, j₀, Epos, fit⟩ := fits_gen Sig.ka k 3
  refine ⟨E, Epos, fun kk x => ?_⟩
  -- The setting: for large `j`, ω = 2^j exceeds every constant below, even though the depth `W` grows with `j`.
  have ev : ∀ᶠ j : ℕ in atTop, (k₀ + k₁ + 22 + 2 * (k₁ + 1) * (c * (2 * (x * (j + 1) + 11) + 1))) * (x * (j + 1) + 6) +
      14 * kk * (c * (2 * (x * (j + 1) + 11) + 1) + 1) + k + 2 ≤ 2 ^ j := by growth
  obtain ⟨j₁, ev⟩ := eventually_atTop.1 ev
  refine ⟨j₀ + j₁, fun j hj g g2 gg => ?_⟩
  have gp : 0 < g := by omega
  have big := ev j (by omega)
  obtain ⟨t₀, fit⟩ := fit j (by omega) g gp gg
  obtain ⟨W, hW⟩ : ∃ W, W = x * (j + 1) := ⟨_, rfl⟩
  rw [← hW] at big ⊢
  obtain ⟨D, hD⟩ : ∃ D, D = W := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = c * (2 * (D + 11) + 1) := ⟨_, rfl⟩
  rw [show c * (2 * (W + 11) + 1) = Q by rw [hQ, hD]] at big
  obtain ⟨ω, hω⟩ : ∃ ω, ω = 2 ^ j := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = 2 ^ (E * j) := ⟨_, rfl⟩
  have Upos : 0 < U := hU ▸ Nat.two_pow_pos _
  rw [← hω, ← hU] at fit ⊢
  rw [← hω] at big
  -- What each later step needs of ω.
  have e₀ : (k₀ + k₁ + 22 + 2 * (k₁ + 1) * Q) * (W + 6) =
    k₀ * (W + 6) + k₁ * (W + 6) + 22 * (W + 6) + 2 * (k₁ + 1) * Q * (W + 6) := by ring
  have for_rows : k₀ * (W + 1) ≤ ω := le_trans (Nat.mul_le_mul_left _ (by omega)) (show k₀ * (W + 6) ≤ ω by omega)
  have for_labels : k₁ * (W + 1) ≤ ω := le_trans (Nat.mul_le_mul_left _ (by omega)) (show k₁ * (W + 6) ≤ ω by omega)
  have for_keys : 22 * (W + 6) ≤ ω := by omega
  have for_circuits : 2 * ((k₁ + 1) * (W + 1)) * Q ≤ ω := le_trans ((le_of_eq (by ring)).trans
    (Nat.mul_le_mul_left (2 * (k₁ + 1) * Q) (show W + 1 ≤ W + 6 by omega))) (by omega)
  have for_saving : 14 * kk * (Q + 1) ≤ ω := by omega
  have for_tree : k + 2 ≤ ω := by omega
  have for_depth : Q ≤ ω := le_trans (Nat.le_mul_of_pos_left _ (by positivity)) for_circuits
  clear big e₀
  -- The bias costs 2^(ω Q z) and compression saves 2^(ω² z).
  refine ⟨ω * Q, ω * ω, W + 1, (K + c + 1) * U, t₀ + y₀ + y₁ + Sig.R + 4 * (D + 11) + 16, by omega, ?_,
    fun z hz L hL pads prf hint => ?_⟩
  · calc _ ≤ 14 * kk * (ω * Q + ω) := by gcongr; omega
      _ = ω * (14 * kk * (Q + 1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ for_saving
  -- Fix a scale `z`. The tree fits on U z coordinates, so it has pads.
  replace prf : HasWeakPrf (U * z) (W * z) D (24 * L) := prf.deep hD.ge
  have zpos : 0 < z := by omega
  replace fit := fit z (by omega) zpos
  have short := fit.short
  have three := fit.chunk
  have mul {a b : ℕ} (h : a ≤ b) : a * z ≤ b * z := Nat.mul_le_mul_right z h
  have uu : ω * z ≤ ω * (ω * z) := Nat.le_mul_of_pos_left _ (by omega)
  have eL : (K + c + 1) * U * z = K * (U * z) + c * (U * z) + U * z := by ring
  have zy : z ≤ (W + 1) * z := Nat.le_mul_of_pos_left _ (by omega)
  have ey : (W + 1) * z = W * z + z := by ring
  have fit' := fit.mono (show k ≤ ω by omega)
  have kpos : 0 < k := by omega
  obtain ⟨lam, pad⟩ := pads _ _ _ _ _ fit' rfl kpos
  -- A hard circuit pair, by Proposition 16.14.
  obtain ⟨M, Γ, small, fits, hard⟩ := circ (n := U * z) (w := W * z) (D := D) (y := (W + 1) * z)
    (g := (k₁ + 1) * (W + 1) * z) (L := 3 * L) (u := ω * z)
    (by omega) (by omega) (by rw [← mul_assoc]; exact mul (Nat.mul_le_mul_right _ k₁.le_succ))
    (by rw [← mul_assoc]; have := mul for_labels; omega) (by rw [← mul_assoc]; have := mul for_labels; omega)
    (le_trans (show _ ≤ z by omega) (Nat.lt_two_pow_self.le.trans (pow (Nat.le_mul_of_pos_left _ (by positivity)))))
    (by rw [← hQ]; exact (le_of_eq (by ring)).trans (mul for_circuits)) (prf.mono (by omega)) (hint.mono (by omega))
  obtain ⟨hC, sys⟩ := sys (ω * z) (ω * (ω * z)) (2 * (D + 11)) M
    (by rw [← hQ]; exact for_depth.trans (Nat.le_mul_of_pos_right _ zpos)) small (Nat.mul_le_mul_right _ (by omega))
  -- Choose labels and columns for which the set system is intersecting.
  have hK : Sig.ka * (1 + 4) < ω := by omega
  obtain ⟨label, col, meets⟩ := fit.exists_meets hK hC
  have : Nonempty (Node.Index g (sizedShape Sig.ka ω k 3 ω gp zpos).h) :=
    ⟨(⟨0, show 0 < 2 * 3 by omega⟩, ⟨∅, by simpa using g2⟩)⟩
  -- The row schemes and the generator family are secure, so the data are hard, as in Lemma 29.6.
  obtain ⟨tree, cut⟩ := laws (L := 3 * L) (y := (W + 1) * z) fit' kpos (by omega) (by omega) (by omega)
    (by rw [← mul_assoc]; exact mul for_rows) (le_trans (by rw [mul_assoc, add_mul]; omega) (mul for_keys)) (by omega)
    (prf.mono (by omega)) (hint.mono (by omega)) label col (pad label col)
  -- Apply Theorem 28.1.
  have cube : (2 ^ L) ^ 3 = 2 ^ (3 * L) := by rw [← pow_mul, mul_comm]
  have less : (1 : ℝ) / ((2 ^ L : ℕ) : ℝ) ^ 3 = lv (3 * L) := by unfold lv; rw [← cube]; push_cast; rfl
  have main := sys (Shape.system _ label col) (shapeLevels _ label col) rfl fit.card_node fit.card_index
    (Nat.mul_pos Sig.ka.succ_pos (sizedShape Sig.ka ω k 3 ω gp zpos).steps_pos) meets
    (fit.finrank_le hK hC meets) Γ fits (2 ^ L) (pow (by omega)) (by rw [less, cube]; exact tree)
    (fun Φ Sr hlen => by rw [less, cube]; exact cut _ Φ Sr hlen hC.chunk) (by rw [less, cube]; exact hard)
  rw [show c * (ω * z) * (2 * (D + 11) + 1) = ω * Q * z by rw [hQ]; ring, ← mul_assoc ω ω z] at main
  exact main

end Pke.WeakPrfs.Lin
