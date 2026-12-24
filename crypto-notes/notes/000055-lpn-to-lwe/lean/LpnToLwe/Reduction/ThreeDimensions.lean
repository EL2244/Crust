import LpnToLwe.Circuits.Monomial
import LpnToLwe.Determinant.Reader
import LpnToLwe.Errors.Hypothesis
import LpnToLwe.LPN.Pads
import LpnToLwe.LPN.Shares
import LpnToLwe.Reduction.Main

/-!
# The reduction with the determinant reader

Section 13, at one length. LPN is used in three dimensions, each much larger than the one before: `k` for the secret
that the determinant reader holds, `k₁` for the pads and `k₂` for the shared instance. Each noise rate then outweighs
the number of things that were built before it.
-/

noncomputable section
namespace LpnToLwe
open Complexity Cryptography

variable {J M L N : ℕ} {ε η : ℝ}

/-- With fixed sets of failing checks, the errors of the gates are independent from one equation to the next. -/
theorem lpnInstance_errors {ι : Type} [Fintype ι] {j k : ℕ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (Fs : Multiset (Finset ℕ))
    (order : ∀ F ∈ Fs, F.card ≤ j) :
    ∃ χ, SmallError j (Fs.card * ((j + 1) * (J * η))) χ ∧ (lpnInstance ι J j k η).errors Fs = χ.iid ι := by
  induction Fs using Multiset.induction_on with
  | empty => exact ⟨0, SmallError.zero.mono (by simp), (map_zero (iidHom ι)).symm⟩
  | cons F Fs ih =>
    rw [Multiset.forall_mem_cons] at order
    obtain ⟨χ, level, first⟩ := lpnInstance_error h0 h1 _ (((lpnInstance ι J j k η).card_paired_le F).trans order.1)
    obtain ⟨χ', level', rest⟩ := ih order.2
    refine ⟨χ + χ', (level.add level').mono (by rw [Multiset.card_cons]; push_cast; linarith), ?_⟩
    rw [iid_add_law, ← first, ← rest, SharedInstance.errors_cons]

/-- Parameters for the modulus `2 ^ J`, `M` equations, `L` unknowns and the noise level `η`. The number `N` bounds all
sizes. -/
structure ThreeDimensions (J M L N : ℕ) (ε η : ℝ) where
  /-- The side of the minors in the determinant reader. -/
  r : ℕ
  /-- A bound on the sizes of the readers. -/
  Z : ℕ
  (k k₁ k₂ : ℕ) (η₀ η₁ η₂ : ℝ)
  (lpn : HardLPN (N ^ 6) ε k N η₀) (lpn₁ : HardLPN (N ^ 6) ε k₁ N η₁) (lpn₂ : HardLPN (N ^ 6) ε k₂ N η₂)
  (rate : η₀ ∈ Set.Icc 0 (1 / 16)) (rate₁ : η₁ ∈ Set.Icc 0 1) (rate₂ : η₂ ∈ Set.Icc 0 1)
  (r_large : 9 ≤ r) (k_large : 12 * r + 4 * J ≤ k) (k₁_pos : 0 < k₁) (k₂_pos : 0 < k₂)
  readerSize : 2 ^ (264 * r ^ 2 + 88 * r * J) ≤ Z
  /-- The determinant reader has room for the secret and for work space. -/
  room : k ^ 6 ≤ 2 ^ r ^ 2
  /-- The index of a row is so short that the monomial reader can hold it. -/
  rowBits : Nat.log 2 M + 2 ≤ 2 ^ r
  decrypts : (1 / 2) ^ k ≤ ε
  padNoise : Z ^ 3 * η₁ ≤ η
  gateNoise : Z ^ 7 * k₁ * η₂ ≤ η
  length : 2 * Z ^ 5 * k₁ * k₂ ≤ L
  (unknowns : L ≤ N) (equations : 2 * (M + 1) ≤ N)

namespace ThreeDimensions
variable (p : ThreeDimensions J M L N ε η)

theorem two_pow_le {e : ℕ} (h : e ≤ 264 * p.r ^ 2 + 88 * p.r * J) : 2 ^ e ≤ p.Z :=
  (Nat.pow_le_pow_right two_pos h).trans p.readerSize

/-- The order of the sizes. -/
theorem sizes : 100 ≤ p.k ∧ J ≤ p.k ∧ p.k ≤ p.Z ∧ p.k ^ 6 ≤ p.Z ∧ 2 ^ J ≤ p.Z ∧ p.Z ≤ N ∧ p.Z * p.Z ≤ N := by
  have ⟨_, _, _, _⟩ := And.intro p.r_large (And.intro p.k_large (And.intro p.k₁_pos p.k₂_pos))
  have k6 : p.k ^ 6 ≤ p.Z := p.room.trans (p.two_pow_le (by omega))
  have kZ : p.k ≤ p.Z := (Nat.le_self_pow (by simp) _).trans k6
  have : 0 < p.Z := by omega
  have ZZ : p.Z * p.Z ≤ N := (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2 * p.Z ^ 3 * p.k₁ * p.k₂)).trans
    (le_of_eq_of_le (by ring) (p.length.trans p.unknowns))
  exact ⟨by omega, by omega, kZ, k6, p.two_pow_le (le_add_left (Nat.le_mul_of_pos_left J (by omega))),
    (Nat.le_mul_self _).trans ZZ, ZZ⟩

/-- The pads come from LPN in dimension `k₁` and from a monomial reader for the index of a row. -/
theorem hasPad : HasPad (2 ^ J) (Fin M) (N ^ 6) (N * ε) (p.Z * (p.Z * p.k₁)) 1 (p.Z * (p.Z * p.η₁)) := by
  obtain ⟨-, Jk, kZ, -, -, -, ZZ⟩ := p.sizes
  have ⟨JZ, ε_nonneg, _⟩ := And.intro (Jk.trans kZ) (And.intro p.lpn.nonneg p.rate₁.1)
  obtain ⟨ρ, -, fits, small⟩ := exists_monomialReader (ZMod (2 ^ J)) (Fin (Nat.log 2 M + 1)) J.succ_pos
  have layers : (Fintype.card (Fin (Nat.log 2 M + 1)) + 1) * ρ.size ≤ p.Z := by
    rw [Fintype.card_fin] at small ⊢
    calc _ ≤ 2 ^ p.r * (2 ^ p.r) ^ (J + 1) :=
          Nat.mul_le_mul p.rowBits ((small.trans (monomialCount_le_pow _ _)).trans (Nat.pow_le_pow_left p.rowBits _))
      _ = 2 ^ (p.r + p.r * (J + 1)) := by rw [← pow_mul, ← pow_add]
      _ ≤ p.Z := p.two_pow_le (by have := Nat.le_self_pow two_ne_zero p.r; linarith [Nat.zero_le (p.r * J), p.r_large])
  refine (p.lpn₁.hasPad p.rate₁.1 p.rate₁.2 ρ (fun g hg => (fits g hg).mono le_rfl one_le_two) ?_ ?_ ε_nonneg p.k₁_pos
    layers (by gcongr)).mono ?_ (by gcongr)
  · simpa using (Nat.lt_pow_succ_log_self one_lt_two _).le
  · have := And.intro (Nat.pow_log_le_add_one 2 M) p.equations
    rw [Fintype.card_fin]; omega
  · rw [← mul_assoc]; gcongr; exact_mod_cast (Nat.mul_le_mul_left p.Z JZ).trans ZZ

/-- The shared instance comes from LPN in dimension `k₂`. -/
theorem secure : (lpnInstance (Fin M) J (4 * p.r + 6) p.k₂ p.η₂).Secure (4 * p.r + 6) (N ^ 6) (p.k₂ * (N * ε)) := by
  have ⟨_, _, ε_nonneg⟩ := And.intro p.sizes (And.intro p.equations p.lpn.nonneg)
  refine fun F few => AffIndist.le (lpnInstance_secure p.lpn₂ (by rw [Fintype.card_fin]; omega) J _ F few) ?_
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega : J ≤ N)) ε_nonneg).trans
    (le_mul_of_one_le_left (by positivity) (by exact_mod_cast p.k₂_pos))

/-- The reduction gives a hard system. Since the determinant reader is balanced, the errors of its gates are
independent. -/
theorem hasSmallErrors : HasSmallErrors (2 ^ J) (Fin M) N (N * (N * ε)) L (4 * p.r + 6) η := by
  obtain ⟨hk, Jk, kZ, k6, QZ, ZN, -⟩ := p.sizes
  have ⟨_, _, _, _⟩ := And.intro p.r_large (And.intro p.k_large (And.intro p.k₁_pos p.equations))
  have ⟨_, _, _⟩ := And.intro (Jk.trans kZ) (And.intro p.rate₁.1 p.rate₂.1)
  have Z_pos : 0 < p.Z := by omega
  have εN : ε ≤ N * ε := le_mul_of_one_le_left p.lpn.nonneg (by exact_mod_cast Z_pos.trans_le ZN)
  have short : p.Z ^ 2 * p.Z * (p.Z * (p.Z * p.k₁)) * 2 ^ 1 * p.k₂ ≤ L := le_of_eq_of_le (by ring) p.length
  -- The three ingredients, and the reduction.
  obtain ⟨pad, padSecure, padLevel⟩ := p.hasPad
  obtain ⟨ρ, small, fits, balanced⟩ := determinantReader (ZMod (2 ^ J)) p.r J (by omega)
  replace small := small.trans p.readerSize
  obtain ⟨R, fixed⟩ := reduction (K := p.Z ^ 2 * p.Z) (γ := ⊤) (p.lpn.le εN) p.rate.1 p.rate.2 hk (p.decrypts.trans εN)
    padSecure (Nat.succ_le_of_lt (by positivity)) (by omega)
    p.secure (Fintype.card_fin _).le p.k₂_pos (fun _ _ _ _ => le_top) le_top
    ρ (by simpa using fits) p.k_large (by simpa [← pow_mul, sq] using p.room) (by gcongr)
    (by rw [Fintype.card_fin]; omega) (QZ.trans ZN) (short.trans p.unknowns)
  obtain ⟨Fs, fixed⟩ := fixed balanced
  obtain ⟨count, order⟩ := R.few Fs (by simp [fixed])
  obtain ⟨χ, level, independent⟩ := lpnInstance_errors (ι := Fin M) (J := J) (k := p.k₂) p.rate₂.1 p.rate₂.2 Fs order
  refine ⟨R.Col, _, R.law, _, χ, R.short.trans short, R.hard, by rw [R.error, fixed, Law.pure_bind, independent],
    (padLevel.nsmul (Fintype.card ρ.Map)).mono (le_trans ?_ p.padNoise), level.mono (le_trans ?_ p.gateNoise)⟩
  · calc _ ≤ (p.Z : ℝ) * (p.Z * (p.Z * p.η₁)) := by gcongr; exact ρ.card_map_le.trans small
      _ = _ := by ring
  · have : ((4 * p.r + 6 : ℕ) : ℝ) + 1 ≤ p.Z := by norm_cast; omega
    calc _ ≤ ((p.Z ^ 2 * p.Z * (p.Z * (p.Z * p.k₁)) : ℕ) : ℝ) * (p.Z * (p.Z * p.η₂)) := by gcongr
      _ = _ := by push_cast; ring

end ThreeDimensions
end LpnToLwe
