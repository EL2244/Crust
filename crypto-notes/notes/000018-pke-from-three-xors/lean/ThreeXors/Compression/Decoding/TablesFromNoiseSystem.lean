import ThreeXors.Compression.Decoding.EncodingOfCellProgram
import ThreeXors.Compression.Decoding.RandomTablesOfPrograms
import ThreeXors.Compression.NoiseSystem.CoinsOnSelectedColumns

/-! # From a noise system to encodings

The first half of the proof of Theorem 13.8. Once the seeds, rows and columns of a noise system are written as strings
of bits (`BlockChart`), its encodings of cell programs are correct and secure in the sense of `SeededTables`. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.IndependentFactors

open Pke.Keys Pke.Keys.W Pke.Obf

variable {X : Type} [Fintype X] [DecidableEq X] {p d σ Z : ℕ}

/-- A way to write the objects of the noise system `C` as strings: the two seeds with `r` and `r'` bits, converted by
circuits of size `c`, and rows and columns with `n₁` and `n₂` bits. It also has `D` tables whose span contains U. -/
structure BlockChart (C : BiasedNoise.BlockSystem X p d σ Z) (r r' c n₁ n₂ D : ℕ) : Type where
  /-- Coordinates for the seed of the public set. -/
  first : Coordinates C.seeds r c
  /-- Coordinates for the seed that selects the columns. -/
  second : Coordinates C.coins.seeds r' c
  /-- A numbering of the coordinates in H. -/
  rows : {i // i ∈ C.coins.rows} ≃ Fin n₁
  /-- A numbering of the other coordinates. -/
  cols : {i // i ∉ C.coins.rows} ≃ Fin n₂
  /-- The spanning tables. -/
  span : Fin D → Table X
  thin_le : C.blocks.thin ≤ Submodule.span F2 (Set.range span)

namespace BlockChart
variable {C : BiasedNoise.BlockSystem X p d σ Z} {r r' c n₁ n₂ D : ℕ} (χ : BlockChart C r r' c n₁ n₂ D)

/-- The point with a given row and a given column. -/
abbrev point (y : V n₁ × V n₂) : X → F2 := (rowCol χ.rows χ.cols).symm y

/-- The coin maps of the noise system, as functions of the column. -/
abbrev words : SeededWords C.blocks.word (V n₁) (V n₂) (V r') Unit C.Ω σ :=
  (C.coins.words (rowCol_fst χ.rows χ.cols) (rowCol_snd χ.rows χ.cols) C.part_circ).seeded (V r')

/-- The encodings of cell programs with this noise system. They do not read the seeds, so nothing is precomputed. -/
noncomputable def tables :
    SeededTables (V n₁) (V n₂) C.Ω (V r) (V r') Unit (C.samplers.Raw (Wire C.coins.Pr)) D where
  coin _ := χ.words.coin ()
  columns := C.coins.columns (rowCol χ.rows χ.cols) χ.second
  ind k y := C.ind (χ.first.point k) (χ.point y)
  span _ y i := χ.span i (χ.point y)
  aux _ := ()
  table q ρ y := χ.words.text C.samplers () q.2 ρ (χ.point y)

include χ

theorem card_rows : C.coins.rows.card = n₁ := by simpa using Fintype.card_congr χ.rows

theorem card_cols : C.coins.rowsᶜ.card = n₂ := by simpa [Finset.card_compl] using Fintype.card_congr χ.cols

/-- The coordinates of the row and of the column are all the coordinates. -/
theorem add_eq_card : n₁ + n₂ = Fintype.card X := by
  rw [← χ.card_rows, ← χ.card_cols, Finset.card_add_card_compl]

theorem card_wire_le : Fintype.card (Wire C.coins.Pr) ≤ 10 * p + 12 :=
  χ.words.card_wire.trans_le (Nat.add_le_add_right (Nat.mul_le_mul_left _ C.products_le) _)

/-- The encodings are thin and biased by Lemma 13.4, and the public set and the selected columns are dense enough. -/
theorem tables_correct {q : ℕ} (hq : 12 * p + 15 ≤ q) : χ.tables.Correct (2 ^ q) (1 / 2 ^ q) := by
  have small {j : ℕ} (h : j ≤ q) : (1 : ℝ) / 2 ^ q ≤ 1 / 2 ^ j :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two h)
  refine ⟨χ.words.zero, fun _ k' P ρ => ?_, fun _ _ P y _ => ?_, ?_, fun i => ?_⟩
  -- The encoding lies in U, and so in the span.
  · obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun F2).1
      (χ.thin_le (χ.words.text_mem C.samplers C.spaces k' P ρ))
    exact ⟨v, fun y _ => (congrFun hv _).symm.trans (Finset.sum_apply ..)⟩
  -- It is right with probability at least 1/2 + 2^-(12p + 15), since there are at most 10p + 12 wires.
  · refine le_trans (add_le_add_right ?_ _) (χ.words.pr_text C.samplers C.spaces C.biased (by positivity) () P y)
    rw [one_div_pow, div_div, ← pow_mul, ← pow_add]
    exact small (le_trans (Nat.add_le_add_left (Nat.add_le_add_right χ.card_wire_le 3) _) (by omega))
  -- (Density).
  · have point (y : V n₁ × V n₂) : (2 : ℝ) / (2 ^ q : ℕ) ≤ (unif (V r)).pr fun k => χ.tables.ind k y = 1 := by
      have := small (j := p + 1) (by omega)
      have dense := C.dense (χ.point y)
      rw [← χ.first.law_point, pr_law] at dense
      rw [pow_succ, ← div_div] at this
      rw [Nat.cast_pow, Nat.cast_two, div_eq_mul_one_div]
      exact le_trans (by linarith) dense
    rw [pr_unif_prod]
    exact ((unif _).const_le_ex point).trans_eq (Law.ex_comm ..)
  -- The selected columns.
  · exact le_trans (by simpa using small (j := p) (by omega)) (C.coins.pr_columns χ.second C.selected i)

/-- The encodings are secure if the noise system is, by Theorem 13.5. Converting a seed to its coordinates costs `c`
gates. -/
theorem tables_secure {S S' : ℕ} {ε : ℝ} (sec : C.Secure S ε) (hS : S' + 2 ^ Fintype.card X + c ≤ S) :
    χ.tables.Secure S' (7 * 2 ^ Fintype.card X * ε) := by
  -- (Coins).
  have coin := C.coins.words_secure (S' := S') (rowCol_fst χ.rows χ.cols) (rowCol_snd χ.rows χ.cols) C.part_circ
    χ.second sec.coins (le_trans (Nat.add_le_add_right (Nat.le_add_right ..) c) hS)
  refine ⟨coin.mono le_rfl (le_mul_of_one_le_left coin.nonneg ?_), fun k' P P' same => ?_⟩
  · linarith [one_le_pow₀ (n := Fintype.card X) (one_le_two (α := ℝ))]
  -- Theorem 13.5, with the seed given by its coordinates and a point by its row and its column.
  have := Indist.map_proj (χ.words.text_indist C.samplers C.spaces (χ.first.secure sec.blocks hS) le_rfl k' P P' same)
    (f := fun z => (z.1, fun y => z.2.2 () (χ.point y))) (by fun_prop)
  simp only [mul_comm (χ.tables.ind _)]
  rw [law_prod, law_prod]
  exact this

/-- A cell program, the randomness of an encoding and the number of spanning tables are O(pd) together, by (Sizes). -/
theorem lens_le (hD : D ≤ d) :
    len (Cellwise (V n₁) (V n₂) C.Ω) + len (C.samplers.Raw (Wire C.coins.Pr)) + D ≤ (20 * p + 44) * d := by
  have := C.coins_le 0
  have := C.coins_le 1
  have := C.mark_le
  have := Nat.mul_le_mul χ.card_wire_le C.guess_le
  have := χ.card_rows ▸ C.rows_le
  have := χ.card_cols ▸ C.cols_le
  rw [len_prod (α := _ × _), len_prod (α := Wire C.coins.Pr → _), len_fun]
  generalize Fintype.card (Wire C.coins.Pr) = w at *
  simp only [len_prod, len_fun, Fintype.card_fun, Fintype.card_fin, ZMod.card, len_F2, mul_add, add_mul, mul_one,
    mul_assoc] at *
  omega

end BlockChart

end Pke.IndependentFactors
