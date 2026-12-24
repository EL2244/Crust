import OilAndVinegar.Mosaic.Counts
import OilAndVinegar.Mosaic.Security

/-!
# One encoding (Section 7.3)

Operators give a noisy mosaic that looks random, though its grid is still much smaller than its tiles. The paper lets
the side `Q` of Behrend's box grow with `d`, but a large constant is enough. The parts of the proof are these.

* `Code` and `Heights`: keys get names that are far apart, so that a step from one name to another is a long climb.
* `Windows`: the images of all keys are windows on one matrix, up to interference of low rank.
* `Tiles`: the windows are cut into tiles, of which few are different.
* `Cells`: when the windows are laid out in a square, their cells can share the rank of the interference.
* `Square`: so the square of images, with some cross terms added, is a mosaic plus noise of low rank.
* `Hybrid` and `Security`: that square looks random, and hence so does a fresh mosaic plus the noise.
* `TimeRules` and `Time`: all of this takes polynomial time.
-/

-- The index types are long products, and so are the instances that say how they are written down.
set_option synthInstance.maxSize 1024

noncomputable section
namespace OilAndVinegar.Mosaic
open Complexity Cryptography Filter Real
open Fintype (card)

/-! ## Counting -/

theorem card_grid (M Q D z : ℕ) : card (Grid (M * z) z Q D) = gridSide M Q D z := by
  simp only [Fintype.card_prod, Fintype.card_finset_len, Fintype.card_fun, Fintype.card_fin, gridSide]

theorem card_colors (M Q D z : ℕ) : card (Colors (M * z) z Q D) = colorCount M Q D z := by
  simp only [Fintype.card_prod, Fintype.card_finset_len, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    colorCount, sq]

theorem card_position (m z t : ℕ) : card (Position m ((m + 1) * z) z t) = tileBlocks (m + 1) z * t := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, tileBlocks,
    add_one_mul, Nat.add_sub_cancel, Nat.add_sub_cancel, mul_comm]

/-- The noise has the rank of one interference for each class of cells. This is a small fraction of the side of the
square. -/
theorem noise_rank_le (m Q D z s : ℕ) {t : ℕ} (t_pos : 0 < t) :
    (card (Class Q D) * interferenceRank (m + 1) ((m + 1) * z) s t : ℝ) ≤
      rankLoss (m + 1) Q D z * (6 * s / t + 1) *
        (card (Position m ((m + 1) * z) z t) * card (Grid ((m + 1) * z) z Q D)) := by
  have t_pos : (0 : ℝ) < t := Nat.cast_pos.2 t_pos
  have M_pos : (0 : ℝ) < m + 1 := by positivity
  have exponent : -((m + 1) * z : ℝ) / (32 * (m + 1) ^ 2) = -z / (32 * (m + 1)) := by field_simp
  have few_exceptional := exceptionalCount_le (m + 1) ((m + 1) * z)
  rw [card_position, card_grid, Fintype.card_prod, Fintype.card_fun]
  simp only [Fintype.card_fin, interferenceRank, rankLoss, tileBlocks, gridSide, Nat.add_sub_cancel]
  push_cast at few_exceptional ⊢
  rw [exponent] at few_exceptional
  set θ := exp (-z / (32 * (m + 1 : ℝ)))
  have θ_pos : 0 < θ := exp_pos _
  calc (D * Q ^ 2 + 1 : ℝ) * (2 * Q) ^ D * (exceptionalCount (m + 1) ((m + 1) * z) * (6 * s + t))
    _ ≤ (D * Q ^ 2 + 1) * (2 * Q) ^ D * (2 * θ * (m + 1) ^ ((m + 1) * z) * (6 * s + t)) := by gcongr
    _ ≤ (D * Q ^ 2 + 1) * (2 * Q) ^ D *
        (2 * θ * (((m + 1) * z + 1) * (((m + 1) * z).choose z * m ^ (m * z))) * (6 * s + t)) := by
      gcongr _ * (_ * ?_ * _)
      exact enough_kept m z
    _ = _ := by
      rw [mul_pow]
      field_simp

/-! ## The encoding -/

variable {F : Type} [Field F] [Fintype F] [Coded F] [Bits F] [Faithful F]

/-- A design and operators give an encoding. Its noise is drawn with one key for each cell, and a uniform `X` for each
mosaic. -/
theorem encoding_of_design {m Q : ℕ} {d z D s t L : ℕ → ℕ} {δ : ℕ → ℝ}
    {design : ∀ n, Design F m (d n) (z n) Q (D n) (s n) (t n)} (fast : Tractable design) (hL : PTime enc L)
    (ops : HasOperators F (fun n => Fin (s n)) (fun n => Fin (t n)) fun n => L n * ((m + 1) ^ d n) ^ 2)
    (low_rank : ∀ᶠ n in atTop, (card (Class Q (D n)) * interferenceRank (m + 1) (d n) (s n) (t n) : ℝ) ≤
      δ n * (card (Position m (d n) (z n) (t n)) * card (Grid (d n) (z n) Q (D n)))) :
    HasEncodingOn F (fun n => Grid (d n) (z n) Q (D n)) (fun n => Colors (d n) (z n) Q (D n)) δ
      (fun n => Position m (d n) (z n) (t n)) fun n => Fin (L n) := by
  obtain ⟨keys, drawn, random⟩ := ops
  obtain ⟨⟩ := fast.sizes
  let coins (n : ℕ) := ((keys n).iid (Cell Q (D n))).prod (unif (Fin (L n) → Tiled F (Fin (s n)) (Box (m + 1) (d n))))
  refine ⟨fun n => (design n).pattern, fun n => (coins n).map fun ω l => (design n).noise ω.1 (ω.2 l), fast.pattern,
    by polytime [fast.noise], ?_, ?_⟩
  · -- The noise has low rank.
    filter_upwards [low_rank] with n low_rank E possible
    obtain ⟨⟨f, X⟩, -, rfl⟩ := Law.mem_support_map.1 possible
    exact (design n).sharedSpaces_noise f X low_rank
  · -- The squares look random, and each is a mosaic plus its noise.
    have squares := squares_look_random fast (.fin hL) (random.fewer_samples _ (.of_forall fun n => by simp [sq]))
    exact noisyMosaics_look_random coins (fun n ω l => (design n).square ω.1 (ω.2 l)) _ squares
      fun n ω l => ⟨_, (design n).square_eq ω.1 (ω.2 l)⟩

/-- **One encoding.** The two boxes have constant sides and logarithmic dimensions, and there are enough code words to
name all the cells. Then operators from side `s` to side `t`, with one input for each block of `L` matrices, give an
encoding. -/
theorem one_encoding {M Q : ℕ} (hM : 2 ≤ M) {D z s t L : ℕ → ℕ} (hD : PTime enc D) (hz : PTime enc z)
    (D_small : PBound enc fun n => 2 ^ D n) (z_small : PBound enc fun n => 2 ^ z n) (hs : PTime enc s)
    (ht : PTime enc t) (hL : PTime enc L) (t_pos : ∀ᶠ n in atTop, 0 < t n)
    (enough_words : ∀ n, (Q : ℝ) ^ (2 * D n) ≤ Real.exp (M * z n / 8))
    (ops : HasOperators F (fun n => Fin (s n)) (fun n => Fin (t n)) fun n => L n * (M ^ (M * z n)) ^ 2) :
    HasEncoding F (fun n => gridSide M Q (D n) (z n)) (fun n => colorCount M Q (D n) (z n))
      (fun n => rankLoss M Q (D n) (z n) * (6 * s n / t n + 1)) (fun n => tileBlocks M (z n) * t n) L := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  have d_small : PBound enc fun n => 2 ^ ((m + 1) * z n) := z_small.two_pow_of_le_mul (m + 1) fun _ => le_rfl
  obtain ⟨design, fast⟩ := exists_design F m (Q := Q) (d := fun n => (m + 1) * z n)
    ⟨by polytime, hz, hD, hs, ht, d_small, D_small⟩ fun n => by simpa [two_mul, pow_add] using enough_words n
  have encoding := encoding_of_design fast hL ops (t_pos.mono fun n => noise_rank_le m Q (D n) (z n) (s n))
  -- Number the places of the grid, the colors and the positions in a tile.
  simp only [← card_grid, ← card_colors, ← card_position]
  exact encoding.rename (fun _ => Fintype.card_fin _) (fun _ => Fintype.card_fin _) (fun _ => Fintype.card_fin _)
    fun _ => rfl

end OilAndVinegar.Mosaic
