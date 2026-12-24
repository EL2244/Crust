import OilAndVinegar.Operators.Sizes

/-!
# Mosaics that share their noise spaces (Section 7.1)

To make tiles out of tiles we need many noisy mosaics at once. They must look random together, and all their noise must
lie in the same two small spaces, one of columns and one of rows. Such a list is called an encoding.
-/

noncomputable section
namespace OilAndVinegar
open Complexity Cryptography Filter Matrix
open Fintype (card)

section OneLength
variable {F L R P G Color : Type} [Field F]

/-- `E l = A Γ_l + H_l B`, where `A` and `B` do not depend on `l` and the inner dimension is at most `r`. -/
def SharedSpaces (E : L → Matrix R R F) (r : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (A : Matrix R I F) (B : Matrix I R F),
    card I ≤ r ∧ ∀ l, ∃ (Γ : Matrix I R F) (H : Matrix R I F), E l = A * Γ + H * B

namespace SharedSpaces
variable {E E' : L → Matrix R R F} {r r' : ℝ}

theorem mono (h : SharedSpaces E r) (le : r ≤ r') : SharedSpaces E r' :=
  let ⟨I, _, A, B, small, factors⟩ := h
  ⟨I, _, A, B, small.trans le, factors⟩

/-- The members of the list, and their rows and columns, may be renamed. -/
theorem submatrix {L' R' : Type} (h : SharedSpaces E r) (member : L' → L) (row : R' → R) :
    SharedSpaces (fun l => (E (member l)).submatrix row row) r := by
  obtain ⟨I, _, A, B, small, factors⟩ := h
  refine ⟨I, _, A.submatrix row id, B.submatrix id row, small, fun l => ?_⟩
  obtain ⟨Γ, H, eq⟩ := factors (member l)
  exact ⟨Γ.submatrix id row, H.submatrix row id, congrArg (·.submatrix row row) eq⟩

/-- For a sum, the common factors are placed side by side. -/
theorem add (h : SharedSpaces E r) (h' : SharedSpaces E' r') : SharedSpaces (fun l => E l + E' l) (r + r') := by
  obtain ⟨I, _, A, B, small, factors⟩ := h
  obtain ⟨I', _, A', B', small', factors'⟩ := h'
  refine ⟨I ⊕ I', inferInstance, fromCols A A', fromRows B B', by simpa using add_le_add small small', fun l => ?_⟩
  obtain ⟨Γ, H, eq⟩ := factors l
  obtain ⟨Γ', H', eq'⟩ := factors' l
  exact ⟨fromRows Γ Γ', fromCols H H', by simp only [fromCols_mul_fromRows, eq, eq', add_add_add_comm]⟩

theorem rank_le [Fintype R] (h : SharedSpaces E r) (l : L) : (E l).rank ≤ 2 * r := by
  obtain ⟨I, _, A, B, small, factors⟩ := h
  obtain ⟨Γ, H, eq⟩ := factors l
  have : (E l).rank ≤ card I + card I := eq ▸ (rank_add_le ..).trans
    (add_le_add (rank_le_card_iff_exists_mul.2 ⟨A, Γ, rfl⟩) (rank_le_card_iff_exists_mul.2 ⟨H, B, rfl⟩))
  have : ((E l).rank : ℝ) ≤ card I + card I := by exact_mod_cast this
  linarith

end SharedSpaces

/-- A list of independent random mosaics in one pattern, with noise added. -/
def noisyMosaics [Finite F] [Finite L] [Finite P] [Finite Color] (pattern : G → G → Color)
    (noise : Law (L → Tiled F P G)) : Law (L → Tiled F P G) :=
  (unif (L → Color → Matrix P P F)).bind fun Y => noise.map fun E l => mosaic pattern (Y l) + E l

end OneLength

variable (F : Type) [Field F] [Fintype F] [Coded F] [Bits F]

/-- An encoding with the grid `G`, the colors `Color`, tiles of side `P`, and one mosaic for each element of `L`. The
shared spaces take up a fraction `δ` of the side. -/
def HasEncodingOn (G Color : ℕ → Type) (δ : ℕ → ℝ) (P L : ℕ → Type) [∀ n, Fintype (G n)] [∀ n, Coded (G n)]
    [∀ n, Fintype (Color n)] [∀ n, Coded (Color n)] [∀ n, Fintype (P n)] [∀ n, Coded (P n)] [∀ n, Fintype (L n)]
    [∀ n, Coded (L n)] : Prop :=
  ∃ (pattern : ∀ n, G n → G n → Color n) (noise : ∀ n, Law (L n → Tiled F (P n) (G n))),
    PTime enc pattern ∧ PDraw enc noise F ∧
      (∀ᶠ n in atTop, ∀ E ∈ (noise n).support, SharedSpaces E (δ n * (card (P n) * card (G n)))) ∧
      LooksRandom fun n => noisyMosaics (pattern n) (noise n)

/-- The paper's encoding `(μ, k, δ; p, L)`, in which all sizes are numbers. -/
abbrev HasEncoding (μ k : ℕ → ℕ) (δ : ℕ → ℝ) (p L : ℕ → ℕ) : Prop :=
  HasEncodingOn F (fun n => Fin (μ n)) (fun n => Fin (k n)) δ (fun n => Fin (p n)) fun n => Fin (L n)

variable {F} {G Color P L : ℕ → Type} [∀ n, Fintype (G n)] [∀ n, Coded (G n)] [∀ n, Fintype (Color n)]
  [∀ n, Coded (Color n)] [∀ n, Fintype (P n)] [∀ n, Coded (P n)] [∀ n, Fintype (L n)] [∀ n, Coded (L n)]
  {G' Color' P' L' : ℕ → Type} [∀ n, Fintype (G' n)] [∀ n, Coded (G' n)] [∀ n, Fintype (Color' n)]
  [∀ n, Coded (Color' n)] [∀ n, Fintype (P' n)] [∀ n, Coded (P' n)] [∀ n, Fintype (L' n)] [∀ n, Coded (L' n)] {δ : ℕ → ℝ}

/-- Only the sizes of the four types matter. -/
theorem HasEncodingOn.rename (h : HasEncodingOn F G Color δ P L) (grid : ∀ n, card (G' n) = card (G n))
    (colors : ∀ n, card (Color' n) = card (Color n)) (tile : ∀ n, card (P' n) = card (P n))
    (length : ∀ n, card (L' n) = card (L n)) (hG : Listed enc G := by polytime) (hC : Listed enc Color := by polytime)
    (hP : Listed enc P := by polytime) (hL : Listed enc L := by polytime) (hG' : Listed enc G' := by polytime)
    (hC' : Listed enc Color' := by polytime) (hP' : Listed enc P' := by polytime) (hL' : Listed enc L' := by polytime) :
    HasEncodingOn F G' Color' δ P' L' := by
  obtain ⟨pattern, noise, _, _, shared, random⟩ := h
  obtain ⟨place, _⟩ := hG'.exists_equiv hG (by simpa using grid)
  obtain ⟨color, _⟩ := hC.exists_equiv hC' (by simp [colors])
  obtain ⟨position, _⟩ := hP'.exists_equiv hP (by simpa using tile)
  obtain ⟨member, _⟩ := hL'.exists_equiv hL (by simpa using length)
  let row (n : ℕ) (r : P' n × G' n) := (position n r.1, place n r.2)
  let renamed (n : ℕ) (E : L n → Tiled F (P n) (G n)) (l : L' n) := (E (member n l)).submatrix (row n) (row n)
  refine ⟨fun n a b => color n (pattern n (place n a) (place n b)), fun n => (noise n).map (renamed n), by polytime,
    by polytime, ?_, (random.rewire renamed (fun n => by fun_prop) fun n => ?_).congr fun n => ?_⟩
  · filter_upwards [shared] with n shared _ possible
    obtain ⟨E, hE, rfl⟩ := Law.mem_support_map.1 possible
    rw [tile, grid]
    exact (shared E hE).submatrix ..
  · let rows := ((position n).prodCongr (place n)).symm
    exact law_bijective ((member n).symm.arrowCongr (reindex rows rows)).bijective
  · rw [noisyMosaics, ← law_bijective ((member n).symm.arrowCongr <| (color n).arrowCongr <|
      reindex (α := F) (position n).symm (position n).symm).bijective]
    ext ψ
    refine Law.ex_congr (unif _) fun Y => (noise n).ex_congr fun E => congrArg ψ ?_
    ext l r c
    simp [renamed, row]

end OilAndVinegar
