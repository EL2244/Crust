import Vrf.Lattice.Proof.Moves.Parts
/-! # One layer of Lemma 4 -/
namespace Vrf.Lattice.Moves
open Finset

/-- If φ' = φ + Δη + ε modulo q ≥ pΔ, and the guard leaves room for ε and η, the quotient gains η. -/
theorem quotient_gain {q Δ p x x' η ε : ℤ} (hq : p * Δ ≤ q) (h : x' ≡ x + Δ * η + ε [ZMOD q])
    (h1 : 0 ≤ x' % q % Δ - ε) (h2 : x' % q % Δ - ε < Δ) (h3 : 0 ≤ x' % q / Δ - η) (h4 : x' % q / Δ - η < p) :
    x' % q / Δ = x % q / Δ + η := by
  have e := Int.mul_ediv_add_emod (x' % q) Δ
  have hx : x % q = x' % q % Δ - ε + Δ * (x' % q / Δ - η) := by
    have : x ≡ x' % q % Δ - ε + Δ * (x' % q / Δ - η) [ZMOD q] := by
      convert ((Int.mod_modEq x' q).trans h).symm.sub_right (Δ * η + ε) using 1
      · ring
      · linear_combination e
    rw [this.eq]; exact Int.emod_eq_of_lt (by nlinarith) (by nlinarith)
  rw [hx, Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt h1 h2]; ring

theorem abs_part {τ r a : ℕ} {f : R} (hf : ∀ k, |f k| ≤ 1) (k : Fin 256) : |part τ r a f k| ≤ 1 := by
  simp only [part, at', Digest.Poly.of_apply]; split_ifs <;> simp [hf]

theorem fanMoves : FanMoves := by
  intro q Δ p τ r n n' A e s s' c γ z z' hq h hs he hγ hz K ⟨g1, g2⟩ j' hj'
  have hγ' := fun k => And.intro (hγ k).1 (hγ k).2.1
  have key (j) (hj : j < τ) (a : Fin r) (i : Fin n) : coef (· / (Δ : ℤ)) (fanPhase q τ K (c + γ) z' j a i) =
      coef (· / (Δ : ℤ)) (fanPhase q τ K c z j a i) + strided τ j γ * part τ r a (s i) := by
    ext k
    obtain ⟨a, ha⟩ := a
    have hk := k.2
    obtain ⟨d, hd⟩ : ∃ d, d = k.val / τ % r := ⟨_, rfl⟩
    have l : d < r ∧ k.val - d * τ < 256 ∧ k.val - d * τ + a * τ < 256 ∧ (k.val - d * τ) / τ % r = 0 ∧ k.val - d * τ + d * τ = k ∧
        (k.val - d * τ + a * τ) / τ % r = a ∧ j + d * τ < r * τ ∧ (j + d * τ) % τ = j ∧ (j + d * τ) / τ = d := by
      generalize k.val = k at hk hd
      clear * - h hk hd ha hj; strides h
    obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9⟩ := l
    have b1 := abs_le.1 (abs_strided_mul (τ := τ) hγ' (he ⟨a, ha⟩ i) j k)
    have b2 := abs_le.1 (abs_strided_mul (τ := r * τ) hγ' (abs_part (τ := τ) (r := r) (a := a) (hs i)) (j + d * τ) ⟨_, l2⟩)
    rw [← part_gain h j l1 γ (pattern_part _ _), part, Digest.Poly.of_apply, if_pos l4, l5, at'_val] at b2
    have k1 := g1 j hj ⟨a, ha⟩ i k
    have k2 := g2 _ l7 i ⟨_, l3⟩
    rw [fanLayer, sum_shift_part h _ _ _ ⟨a, ha⟩ l6.symm, l8, l9, Nat.add_sub_cancel, l5, at'_val] at k2
    have m := phase_gain q A (fanMessage Δ τ r s) e s' (z j) (strided τ j c) (strided τ j γ) ⟨a, ha⟩ i k
    rw [← strided_add, ← hz j hj, fanMessage, coef_mul, mul_left_comm, Math.Ring.intCast_mul_apply] at m
    unfold Keeps at k1 k2
    exact quotient_gain (p := p) (by rw [hq]; push_cast; omega) m (by linarith! [k1.1]) (by linarith! [k1.2]) (by linarith! [k2.1])
      (by linarith! [k2.2])
  have l : j' % τ < τ ∧ j' / τ < r ∧ j' % τ + j' / τ * τ = j' := by clear * - h hj'; strides h
  funext i
  simp only [fanLayer, key _ l.1, part_add, part_gain h _ l.2.1 γ (pattern_part _ _), l.2.2, mul_add, sum_add_distrib, Pi.add_apply,
    mul_left_comm _ (strided (r * τ) j' γ), ← mul_sum, sum_part h]
end Vrf.Lattice.Moves
