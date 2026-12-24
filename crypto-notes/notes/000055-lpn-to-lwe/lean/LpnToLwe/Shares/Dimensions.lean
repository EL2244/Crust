import LpnToLwe.LPN.Pads
import LpnToLwe.LPN.Shares
import LpnToLwe.Reduction.Matrix
import LpnToLwe.Shares.Halving
import LpnToLwe.Shares.Logarithmic

/-!
# Choosing the dimensions

Section 17.2 makes four things in turn: shared instances with about `Q`, about `log Q` and 128 shares, and a system with
a uniform matrix. The noise of each is the noise of its own pads, plus that of the one before times about the length of
a key. So we choose the dimensions from last to first, each large enough to outweigh everything that follows.

All other sizes are below one number `Z`. We show of each of the four things that its noise can be made any negative
power of `Z`, while its length is some power of `Z`.
-/

noncomputable section
namespace LpnToLwe

/-- We build systems of `M` equations modulo `2 ^ J`. The readers and the generator have sizes below `Z`, all sizes are
below `N`, and attackers of size `N ^ 6` have an advantage of at most `ε` against LPN and the generator. -/
structure Scale where
  (J M N Z : ℕ)
  ε : ℝ

namespace Scale
variable (s : Scale)

/-- A pad distribution with symbols of one bit. -/
abbrev HasPad (d : ℕ) (η : ℝ) : Prop := LpnToLwe.HasPad (2 ^ s.J) (Fin s.M) (s.N ^ 6) (s.Z ^ 3 * s.ε) d 1 η

/-- A shared instance. Its advantage per column is that of the pads. -/
abbrev HasInstance (h j L : ℕ) (η : ℝ) : Prop :=
  LpnToLwe.HasInstance (2 ^ s.J) (Fin s.M) (s.N ^ 6) (s.Z ^ 3 * s.ε) h j L η ⊤

/-- A pseudorandom system with a uniform matrix. -/
abbrev HasHardSystem (L : ℕ) (η : ℝ) : Prop :=
  LpnToLwe.HasHardSystem (2 ^ s.J) (Fin s.M) s.N (s.N * (s.Z ^ 3 * s.ε)) L η ⊤

end Scale

/-- What the proof of Theorem 1.2 draws on. LPN in dimension `k` has a noise rate of at most `k ^ (-1 / r)`. -/
structure Supply (r : ℕ) extends Scale where
  (space time : ℕ)
  lpn : ∀ e : ℕ, 0 < e → ∃ η : ℝ, 0 ≤ η ∧ η ≤ 1 / (Z : ℝ) ^ e ∧ HardLPN (N ^ 6) ε (Z ^ (r * e)) N η
  generator : HasGenerator (N ^ 6) ε N 1 space time
  /-- A reader for the index of an equation, from which the pads are made. -/
  rowReader : ∃ (bits : ℕ) (ρ : Reader (ZMod (2 ^ J)) (Fin bits)),
    M ≤ 2 ^ bits ∧ 2 ^ bits ≤ N ∧ bits < Z ∧ ρ.size ≤ Z ∧ ρ.Fits (2 ^ J) 2
  /-- A reader for `J + 4` seeds and a work space. -/
  seedReader : ∃ ρ : LinearReader (ZMod (2 ^ J)) (Fin (J + 4) × Fin space ⊕ Fin (5 * space)) (ZMod 3),
    ρ.toReader.size ≤ Z ∧ ρ.toReader.Fits (3 * 2 ^ J) 2
  /-- The cost of halving, once there are only `J + 4` shares. -/
  halving : ∃ t ≥ 8, J + 4 ≤ 2 ^ t ∧ (time + 1) ^ 7 * (2048 * space) ^ (18 * t) ≤ Z
  long : J + 16 ≤ space
  modulus : 128 * 2 ^ J ≤ Z
  space_le : space ≤ Z
  time_le : time ≤ Z
  negligible : (1 / 2) ^ Z ≤ ε
  r_pos : 0 < r

namespace Supply
variable {r : ℕ} (s : Supply r)

theorem large : 128 ≤ s.Z ∧ s.J ≤ s.Z := by have := s.modulus; have := s.J.lt_two_pow_self; omega

theorem Z_pos : 0 < s.Z := by linarith [s.large.1]

theorem ε_nonneg : 0 ≤ s.ε := le_trans (by positivity) s.negligible

theorem ε_le : s.ε ≤ s.Z ^ 3 * s.ε := le_mul_of_one_le_left s.ε_nonneg (one_le_pow₀ (Nat.one_le_cast.2 s.Z_pos))

theorem inv_pow_le_one (e : ℕ) : 1 / (s.Z : ℝ) ^ e ≤ 1 :=
  div_le_one_of_le₀ (one_le_pow₀ (Nat.one_le_cast.2 s.Z_pos)) (by positivity)

theorem rows_le : Fintype.card (Fin s.M) ≤ s.N :=
  let ⟨_, _, rows, samples, _⟩ := s.rowReader
  (Fintype.card_fin _).trans_le (rows.trans samples)

theorem hasGenerator : HasGenerator (s.N ^ 6) (s.Z ^ 3 * s.ε) s.N 1 s.space s.time := fun κ _ few =>
  (s.generator κ few).imp fun _ secure X _ g hg table => (secure X g hg table).le s.ε_le

/-- Lemma 9.2 gives pads with as little noise as we like. -/
theorem hasPad (e : ℕ) : s.HasPad (s.Z ^ (r * (e + 3) + 3)) (1 / (s.Z : ℝ) ^ e) := by
  obtain ⟨η, nonneg, rare, lpn⟩ := s.lpn (e + 3) (by omega)
  obtain ⟨bits, ρ, rows, samples, few, size, fits⟩ := s.rowReader
  have pos := s.Z_pos
  have digits := s.large.2
  have hε := s.ε_nonneg
  refine (lpn.hasPad (n := s.Z * s.Z) nonneg (rare.trans (s.inv_pow_le_one _)) ρ fits (by simpa) (by simpa) hε
    (by positivity) (by simpa using Nat.mul_le_mul few size)
    ((Nat.mul_le_mul_right _ digits).trans_eq (by ring))).mono ?_ ?_ <;> push_cast
  · calc _ ≤ s.Z * s.Z * (s.Z * s.ε) := by gcongr
      _ = _ := by ring
  · calc _ ≤ s.Z * s.Z * (s.Z * (1 / (s.Z : ℝ) ^ (e + 3))) := by gcongr
      _ = _ := by field_simp; ring

end Supply

variable {r : ℕ}

/-- The things described by `Has` can have the noise level `Z ^ (-e)` for any `e`, at the length `Z ^ E` for an `E` that
depends only on `e` and `r`. -/
def Scalable (r : ℕ) (Has : Supply r → ℕ → ℝ → Prop) : Prop :=
  ∀ e : ℕ, ∃ E : ℕ, ∀ s : Supply r, s.Z ^ E ≤ s.N → Has s (s.Z ^ E) (1 / (s.Z : ℝ) ^ e)

/-- This survives a construction that costs `Z ^ C` keys: choose its pads first, and then what it is built from. -/
theorem Scalable.step {A B : Supply r → ℕ → ℝ → Prop} (before : Scalable r A) (C : ℕ)
    (construct : ∀ (s : Supply r) (d L : ℕ) (η padNoise : ℝ), 1 ≤ d → 1 ≤ L → 0 ≤ η → 0 ≤ padNoise →
      s.Z ^ C * (d * 2 * L) ≤ s.N → s.HasPad d padNoise → A s L η →
      ∀ L' ≥ s.Z ^ C * (d * 2 * L), ∀ η' ≥ (s.Z ^ C : ℕ) * (d * η + padNoise), B s L' η') : Scalable r B := fun e => by
  obtain ⟨D, hD⟩ : ∃ D, r * (C + e + 1 + 3) + 3 = D := ⟨_, rfl⟩
  obtain ⟨E, has⟩ := before (D + (C + e + 1))
  refine ⟨C + (D + 1 + E), fun s room => ?_⟩
  have pos := s.Z_pos
  have two : 2 ≤ s.Z := by linarith [s.large.1]
  have length : s.Z ^ C * (s.Z ^ D * 2 * s.Z ^ E) ≤ s.Z ^ (C + (D + 1 + E)) := by simp only [pow_add, pow_one]; gcongr
  refine construct s _ _ _ _ (Nat.pow_pos pos) (Nat.pow_pos pos) (by positivity) (by positivity) (length.trans room)
    (hD ▸ s.hasPad (C + e + 1)) (has s ((Nat.pow_le_pow_right pos (by omega)).trans room)) _ length _ ?_
  calc _ = (s.Z : ℝ) / s.Z ^ (e + 1) := by field_simp; ring
    _ ≥ 2 / (s.Z : ℝ) ^ (e + 1) := by gcongr; exact_mod_cast two
    _ = _ := by push_cast; field_simp; ring

/-- Step 0, by Lemma 9.1. -/
theorem scalable_first : Scalable r fun s => s.HasInstance (3 * 2 ^ s.J) 2 := fun e => by
  refine ⟨r * (e + 2), fun s _ => ?_⟩
  obtain ⟨η, nonneg, rare, lpn⟩ := s.lpn (e + 2) (by omega)
  obtain ⟨large, digits⟩ := s.large
  have pos := s.Z_pos
  refine (HardLPN.hasInstance (lpn.le s.ε_le) s.rows_le nonneg
    (rare.trans (s.inv_pow_le_one _)) (s.ε_nonneg.trans s.ε_le)
    (digits.trans (Nat.le_self_pow (Nat.mul_pos s.r_pos (by omega)).ne' _))).mono (s.ε_nonneg.trans s.ε_le)
    le_rfl le_rfl ?_ le_rfl
  calc _ ≤ s.Z * (s.Z * (1 / (s.Z : ℝ) ^ (e + 2))) := by gcongr; exact_mod_cast (by omega : 3 ≤ s.Z)
    _ = _ := by field_simp; ring

theorem le_key_length {d L : ℕ} (hL : 1 ≤ L) : d ≤ d * 2 * L := by nlinarith

/-- Step 1, by Proposition 17.1. -/
theorem scalable_logarithmic : Scalable r fun s => s.HasInstance (s.J + 4) 1 :=
  scalable_first.step 19 fun s d L η padNoise hd hL hη hpad room pad base L' length η' noise => by
    have hε := s.ε_nonneg.trans s.ε_le
    have long := s.long
    have small := s.modulus
    obtain ⟨ρ, size, fits⟩ := s.seedReader
    let kit : Kit _ _ _ _ := ⟨pad, s.hasGenerator, base, hε, hη, hpad, hd, hL, le_top, by omega, by omega⟩
    have sizes : kit.LogarithmicSizes (T := s.J + 2) ρ s.Z :=
      { fits, size, order := one_le_two, space := s.space_le, time := s.time_le
        shares := show 3 * 2 ^ s.J ≤ 2 ^ (s.J + 2) by rw [pow_add]; omega
        seeds := show s.J + 4 ≤ s.space by omega
        subsets := show 2 ^ (s.J + 4) ≤ s.Z by rw [pow_add]; omega
        outputs := (Nat.mul_le_mul (Nat.pow_le_pow_right s.Z_pos (by omega)) (le_key_length hL)).trans room }
    exact HasInstance.mono sizes.has hε le_rfl length ((nsmul_eq_mul _ _).trans_le noise) le_top

/-- Step 2, by Proposition 15.5. -/
theorem scalable_128 : Scalable r fun s => s.HasInstance 128 1 :=
  scalable_logarithmic.step 1 fun s d L η padNoise hd hL hη hpad room pad base L' length η' noise => by
    have hε := s.ε_nonneg.trans s.ε_le
    have long := s.long
    obtain ⟨t, ht, shares, cost⟩ := s.halving
    exact (HasInstance.halving base pad s.hasGenerator hε hη hpad hL le_top hd (by omega) (by omega) shares ht
      (Nat.le_mul_of_pos_left _ (by omega)) (cost.trans (pow_one _).ge)
      ((Nat.mul_le_mul_left _ (le_key_length hL)).trans room)).mono hε le_rfl length noise le_top

/-- Step 3, by Proposition 15.6. -/
theorem scalable_system : Scalable r fun s => s.HasHardSystem :=
  scalable_128.step (r * 104) fun s d L η₁ padNoise hd hL hη hpad room pad base L' length η' noise => by
    obtain ⟨η, nonneg, rare, lpn⟩ := s.lpn 1 one_pos
    rw [mul_one] at lpn
    rw [pow_mul] at room length noise
    have large := s.large.1
    have dimension : s.Z ≤ s.Z ^ r := Nat.le_self_pow s.r_pos.ne' _
    have modulus : 2 ^ s.J ≤ s.N := le_trans (by linarith [s.modulus]) <|
      (Nat.le_self_pow (n := 104) (by omega) (s.Z ^ r)).trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans room)
    exact (hasHardSystem (lpn.le s.ε_le) pad base nonneg
      (rare.trans (by rw [pow_one]; gcongr; exact_mod_cast (by omega : 16 ≤ s.Z))) (by omega)
      ((pow_le_pow_of_le_one (by norm_num) (by norm_num) dimension).trans (s.negligible.trans s.ε_le)) hd (by omega) hL
      le_top hpad hη s.rows_le modulus (le_trans (by ring_nf; rfl) room)).mono le_rfl
      (le_trans (by ring_nf; rfl) length) (by exact_mod_cast noise) le_top

end LpnToLwe
