import ThreeXors.Compression.Decoding.WeakeningCorrectness
import ThreeXors.Compression.NoiseSystem.CoinsOnSelectedColumns
import ThreeXors.PublicKeys.CircuitFamilies.ReadingCircuit
import ThreeXors.PublicKeys.CircuitFamilies.SeededShortEncodings

/-! # Compression schemes as circuits

A form of Theorem 13.8 with a good list of points fixed. A noise system that saves a factor 2^ℓ gives compression
schemes with the same saving, up to a factor that depends on the bias and the number of copies
(`HasBlockSystem.hasTexts`). -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.BiasedNoise

open Pke.Keys Pke.Obf

/-- Bounds the size Z₁ of the circuit that makes a compressed encoding. With 2^b copies at 2^(p+1) d points each, it is
at most 2^(6p + b + 40) σ d. -/
private theorem compressed_encoding_size_le {p b σ d g m l₀ l₁ l r : ℕ} (hσ : 0 < σ) (hg : g ≤ d) (hm : m ≤ d)
    (h₀ : l₀ ≤ d) (h₁ : l₁ ≤ d) (hl : l ≤ 13 * d) (hr : r ≤ 10 * p + 12) :
    2 ^ b * (2 ^ (p + 1) * d * (3 * (r + 1) ^ 3 + 4 * (r + 1) * σ + 2 * σ + 5) + 2 * r * g + 2 * m + l₀ + l₁) + l ≤
      2 ^ (6 * p + b + 40) * (σ * d) := by
  obtain ⟨P, hP⟩ : ∃ P, P = 2 ^ p := ⟨_, rfl⟩
  have one : 1 ≤ P := hP ▸ Nat.one_le_two_pow
  have wires : r + 1 ≤ 13 * P := by have := p.lt_two_pow_self; omega
  have cube : P ≤ P ^ 3 := Nat.le_self_pow (by decide) P
  -- Each term of one copy is at most a constant times Q = 2^(4p) σ d.
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = P ^ 4 * (σ * d) := ⟨_, rfl⟩
  have Pd_le : P * d ≤ Q := hQ ▸ Nat.mul_le_mul (Nat.le_self_pow (by decide) P) (Nat.le_mul_of_pos_left d hσ)
  have d_le : d ≤ Q := (Nat.le_mul_of_pos_left d one).trans Pd_le
  have one_entry : 3 * (r + 1) ^ 3 + 4 * (r + 1) * σ + 2 * σ + 5 ≤ 7000 * (P ^ 3 * σ) := by
    have b₀ : (r + 1) ^ 3 ≤ 2197 * P ^ 3 := (Nat.pow_le_pow_left wires 3).trans_eq (by ring)
    have b₁ : P ^ 3 ≤ P ^ 3 * σ := Nat.le_mul_of_pos_right _ hσ
    have b₂ : (r + 1) * σ ≤ 13 * (P ^ 3 * σ) :=
      (Nat.mul_le_mul_right σ (wires.trans (Nat.mul_le_mul_left 13 cube))).trans_eq (mul_assoc ..)
    have b₃ : σ ≤ P ^ 3 * σ := Nat.le_mul_of_pos_left σ (one.trans cube)
    rw [mul_assoc 4]
    omega
  have all_entries : 2 ^ (p + 1) * d * (3 * (r + 1) ^ 3 + 4 * (r + 1) * σ + 2 * σ + 5) ≤ 14000 * Q :=
    (Nat.mul_le_mul_left _ one_entry).trans_eq (by rw [hQ, pow_succ, ← hP]; ring)
  have guesses : r * g ≤ 13 * Q :=
    (Nat.mul_le_mul ((Nat.le_succ r).trans wires) hg).trans ((mul_assoc ..).trans_le (Nat.mul_le_mul_left 13 Pd_le))
  calc _ ≤ 2 ^ b * (14030 * Q) + 2 ^ b * (13 * Q) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (by rw [mul_assoc 2 r]; omega))
          (le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos b)))
    _ ≤ 2 ^ b * (2 ^ 40 * Q) := by rw [← mul_add]; exact Nat.mul_le_mul_left _ (by omega)
    _ = 2 ^ (4 * p + b + 40) * (σ * d) := by rw [hQ, hP]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (by omega))

/-- **A form of Theorem 13.8.** We write the seeds as strings, choose a list of 2^(p+1) d points that can be read from,
and bound the sizes. -/
theorem HasBlockSystem.hasTexts {p a ℓ S : ℕ} {ε : ℝ} (h : HasBlockSystem p a ℓ S ε) : HasTexts 40 (6 * p) a ℓ S ε := by
  obtain ⟨X, _, _, d, σ, C, card, hσ, saving, sec⟩ := h
  have hd : 0 < d := (Nat.two_pow_pos _).trans_le C.cols_le
  refine ⟨_, σ * d, card, Nat.mul_pos hσ hd, saving, fun b S' Z₀ eZ hS => ?_⟩
  have short := (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos ℓ)).trans saving
  have hZ := Nat.pow_le_pow_right two_pos card
  clear saving card
  generalize 2 ^ a = Z at *
  -- Write the two seeds as strings.
  obtain ⟨r, hr, ⟨a⟩⟩ := exists_coordinates C.seeds C.len_le
  obtain ⟨r', hr', ⟨a'⟩⟩ := exists_coordinates C.coins.seeds C.len_le'
  have sum := C.coins.rows.card_add_card_compl
  -- `Y` bounds all the numbers.
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 2 ^ (6 * p + b + 1) * Z := ⟨_, rfl⟩
  have bZ : Z ≤ Y := hY ▸ Nat.le_mul_of_pos_left Z (Nat.two_pow_pos _)
  have pw {j : ℕ} (h : j ≤ 6 * p + b + 1) : 2 ^ j ≤ Y :=
    hY ▸ (Nat.pow_le_pow_right two_pos h).trans (Nat.le_mul_of_pos_right _ ((Nat.two_pow_pos _).trans_le hZ))
  have two : 2 ≤ Y := pw (j := 1) (by omega)
  have bD : 2 ^ (p + 1) ≤ Y := pw (by omega)
  have bB : 2 ^ b ≤ Y := pw (by omega)
  have bb : b ≤ Y := Nat.lt_two_pow_self.le.trans bB
  have bN : 2 ^ Fintype.card X ≤ Y := hZ.trans bZ
  have bd : d ≤ Y := ((Nat.le_mul_of_pos_left d hσ).trans short).trans bN
  have bn : Fintype.card X ≤ Y := Nat.lt_two_pow_self.le.trans bN
  have b₁ : len (V C.coins.rows.card) ≤ Y := by simpa using le_trans (by omega) bn
  have b₂ : len (V C.coins.rowsᶜ.card) ≤ Y := by simpa using le_trans (by omega) bn
  have br : len (V r) ≤ Y := by simpa using hr.trans bZ
  have br' : len (V r') ≤ Y := by simpa using hr'.trans bZ
  have bU : len Unit ≤ Y := by simp
  rw [← hY] at eZ
  subst eZ
  have loss : 2 ^ Fintype.card X + Z * (Z + 1) ≤ Y ^ 40 := by monomial_bound two
  -- Split the points into rows and columns. The coins of a row look uniform on the selected columns.
  obtain ⟨e, row, col⟩ := exists_row_column_split C.coins.rows
  let Δ := (C.coins.words row col C.part_circ).seeded (V r')
  have selected := C.coins.pr_columns (e := e) a' C.selected
  have coin := C.coins.words_secure (S' := S' + 2 ^ Fintype.card X) row col C.part_circ a' sec.coins (by omega)
  have hcol : HasCirc (C.coins.columns e a') _ := IsProj.comp_circ (g := fun (T : Table X) i => T (e.symm (0, i)))
    (by fun_prop) (C.sel_circ.comp a'.point_circ)
  have few : Fintype.card Δ.Pr ≤ p := C.products_le
  -- Choose the list of points, and build the scheme for it.
  obtain ⟨J, read, sound, often, small⟩ := W.exists_reader_mean C.blocks.thin (unif (V r)) (fun v => C.ind (a.point v))
    (Nat.two_pow_pos (p + 1)) C.dim_le le_rfl (by positivity)
  have half : (2 : ℝ) / (2 ^ (p + 1) : ℕ) = 1 / 2 ^ p := by push_cast; field_simp; ring
  obtain ⟨R, _, _, _, _, T, -, correct, secure, sized⟩ := W.exists_compression_scheme_of_reader
    (S' := S') (b := b) (c' := 0) (Z₀ := Y ^ 40) (Z₁ := 2 ^ (6 * p + b + 40) * (σ * d)) (Z₂ := Y ^ 40) Δ
    C.spaces C.biased (by positivity) (a.secure (S' := S' + 2 ^ Fintype.card X) sec.blocks (by omega)) C.samplers
    (fun x => by simpa only [half, ← a.law_point, pr_law] using C.dense x)
    (fun i => le_trans (half ▸ by gcongr; exact one_le_two) (selected i))
    coin (C.ind_circ.comp a.point_circ) hcol (IsProj.const ()).hasCirc (fun o => (IsProj.const (Δ.coin () o)).hasCirc)
    sound often small rfl le_rfl (by monomial_bound two)
    (compressed_encoding_size_le hσ C.guess_le C.mark_le (C.coins_le 0) (C.coins_le 1) (by
      have := C.rows_le
      have := C.cols_le
      simp only [len_prod, len_fun, Fintype.card_fun, Fintype.card_fin, ZMod.card, len_F2, mul_add, mul_one] at *
      omega) (by omega))
    (by monomial_bound two)
  refine ⟨_, _, r, r', C.Ω, _, R, _, _, _, inferInstance, inferInstance, _, _, _, ‹_›, ‹_›, _, _, inferInstance, T, sum,
    correct.mono (by positivity) (Nat.pow_le_pow_right two_pos (by omega)) ?_,
    ⟨secure.coin.mono le_rfl ?le, fun k P P' h => (secure.make k P P' h).mono le_rfl ?le⟩, sized⟩
  -- The bias of an encoding is at least 2^-(12p + 25).
  · have bias : (1 : ℝ) / 2 ^ (2 * (6 * p) + 25) ≤ (1 / 2 ^ p) ^ 2 / 2 ^ (10 * Fintype.card Δ.Pr + 12 + 3) := by
      rw [one_div_pow, div_div, ← pow_mul, ← pow_add]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
    have : ((1 / 2 ^ p) ^ 2 / 2 ^ (10 * Fintype.card Δ.Pr + 12 + 3) : ℝ) ≤ 1 := by
      rw [one_div_pow, div_div, ← pow_mul, ← pow_add]
      exact div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity)
    gcongr
    exact sub_nonneg.2 (pow_le_one₀ (by positivity) this)
  -- The loss in advantage is at most Y^40.
  · have : 2 ^ b * (7 * 2 ^ Fintype.card X) ≤ Y ^ 40 := by monomial_bound two
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) coin.nonneg

end Pke.BiasedNoise
