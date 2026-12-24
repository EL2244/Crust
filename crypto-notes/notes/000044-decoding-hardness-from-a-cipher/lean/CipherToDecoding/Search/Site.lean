import CipherToDecoding.Search.Guess

/-!
# The positions used in testing one bit of the key

Step 2 of Proposition 9.2. We have a predictor for the bit `u j`, know the final key near `j` and below `p`, and want to
learn its bit at `p`. A wrong bit there causes an error that travels down the positions `p - 1, p - 3, …` as far as a
chain will carry it. The *depth* of a pair is this distance.

The rows of the last matrix are mixed in two ways. The *far* positions, which the error reaches only rarely, are added
at random to the position `j`. The positions that determine the depth are *scrambled* by adding to them a random hash of
the bits above `j`. Unlike the paper, we keep the positions that are added apart from those that they are added to. The
mixing matrices then commute and are their own inverses, and all depths have the same probability.
-/

noncomputable section
namespace CipherToDecoding.Search
open Complexity Finset Matrix

/-- The predicted position `j` and the tested position `p`. Errors will have probability about `2 ^ (-ℓ)`. -/
structure Site (E : Cipher) where
  ℓ : ℕ
  (j p : ZMod E.n)
  three_le : 3 ≤ ℓ
  fits : 60 * ℓ < E.n
  apart : ∀ x : ℤ, -30 * ℓ ≤ x → x ≤ 30 * ℓ → p + x ≠ j

namespace Site
variable {E : Cipher} (σ : Site E) {a b c : ZMod E.n}

/-- The position `p + x`. -/
abbrev near (x : ℤ) : ZMod E.n := σ.p + x

/-- The positions `p + 1` and `p, p - 2, …, p - 10 ℓ`. -/
def scrambled : Finset (ZMod E.n) := insert (σ.near 1) ((range (5 * σ.ℓ + 1)).image fun i : ℕ => σ.near (-2 * i))

/-- The `14 ℓ + 1` positions above `j`. -/
def hashed : Finset (ZMod E.n) := (range (14 * σ.ℓ + 1)).image fun i : ℕ => σ.j + (i + 1 : ℤ)

/-- The far positions, for `i < 4 ℓ`. -/
def far (i : ℕ) : ZMod E.n := σ.near (-1 - 2 * (σ.ℓ + i))

/-- A block has the depth `d < 4 ℓ` if it shows this pattern on the scrambled positions. An error then travels `ℓ + d`
steps, to the far position `d`. -/
def pattern (d : ℕ) : Block E.n := fun a => if a = σ.near 1 ∨ a = σ.near (-2 * (σ.ℓ + d + 1)) then 1 else 0

/-- The share of the blocks that have a given depth. -/
def share : ℝ := 1 / 2 ^ σ.scrambled.card

theorem share_pos : 0 < σ.share := one_div_pos.2 (pow_pos two_pos _)

theorem share_le_one : σ.share ≤ 1 := (pr_shows σ.scrambled 0).ge.trans (Law.pr_le_one _ _)

theorem of_mem_scrambled (h : a ∈ σ.scrambled) :
    ∃ x : ℤ, a = σ.near x ∧ -10 * σ.ℓ ≤ x ∧ x ≤ 1 ∧ (x = 1 ∨ x % 2 = 0) := by
  rcases mem_insert.1 h with rfl | h
  · exact ⟨1, rfl, by omega⟩
  · obtain ⟨i, hi, rfl⟩ := mem_image.1 h
    exact ⟨_, rfl, by have := mem_range.1 hi; omega⟩

theorem of_mem_hashed (h : a ∈ σ.hashed) : ∃ y : ℤ, a = σ.j + y ∧ 1 ≤ y ∧ y ≤ 14 * σ.ℓ + 1 := by
  obtain ⟨i, hi, rfl⟩ := mem_image.1 h
  exact ⟨_, rfl, by have := mem_range.1 hi; omega⟩

theorem near_inj {x y : ℤ} (h : y ≤ x + 60 * σ.ℓ ∧ x ≤ y + 60 * σ.ℓ) : σ.near x = σ.near y ↔ x = y :=
  have := σ.fits
  offset_inj σ.p (by omega) (by omega)

theorem card_scrambled_le : σ.scrambled.card ≤ 6 * σ.ℓ := by
  refine (card_insert_le _ _).trans ((Nat.succ_le_succ card_image_le).trans ?_)
  have := σ.three_le
  rw [card_range]
  omega

theorem card_hashed : σ.hashed.card = 14 * σ.ℓ + 1 := by
  refine (card_image_of_injOn fun x hx y hy e => ?_).trans (card_range _)
  have hx := mem_range.1 hx
  have hy := mem_range.1 hy
  have := σ.fits
  have := (offset_inj σ.j (x := x + 1) (y := y + 1) (by omega) (by omega)).1 e
  omega

/-- An error of probability `2 ^ (-7 ℓ)` is small even among the blocks that show a pattern. -/
theorem tiny_le {S : Finset (ZMod E.n)} (hS : S ⊆ σ.scrambled) :
    (1 / 2 ^ (7 * σ.ℓ) : ℝ) ≤ 1 / 2 ^ σ.ℓ * (1 / 2 ^ S.card) := by
  rw [one_div_mul_one_div, ← pow_add]
  have := (card_le_card hS).trans σ.card_scrambled_le
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))

theorem j_notMem_scrambled : σ.j ∉ σ.scrambled := fun h =>
  let ⟨x, e, _⟩ := σ.of_mem_scrambled h
  have := σ.three_le
  σ.apart x (by omega) (by omega) e.symm

/-! ## Mixing the rows -/

/-- The position `b` may be added to the position `a`. -/
def Mixes (a b : ZMod E.n) : Prop := a ∈ σ.scrambled ∧ b ∈ σ.hashed ∨ a = σ.j ∧ ∃ i < 4 * σ.ℓ, b = σ.far i

/-- No position that is added to others is itself changed. -/
theorem Mixes.not_mixes {σ : Site E} (h : σ.Mixes a b) : ¬σ.Mixes b c := by
  have := σ.three_le
  have := σ.fits
  rcases h with ⟨-, hashed⟩ | ⟨-, i, hi, rfl⟩ <;> rintro (⟨scrambled, -⟩ | ⟨e, -⟩)
  · obtain ⟨x, rfl, hx⟩ := σ.of_mem_scrambled scrambled
    obtain ⟨y, e, hy⟩ := σ.of_mem_hashed hashed
    exact σ.apart (x - y) (by omega) (by omega) (by rw [Int.cast_sub, ← add_sub_assoc]; exact sub_eq_of_eq_add e)
  · obtain ⟨y, rfl, hy⟩ := σ.of_mem_hashed hashed
    have := (offset_inj σ.j (x := y) (y := 0) (by omega) (by omega)).1 (by rw [e, Int.cast_zero, add_zero])
    omega
  · obtain ⟨x, e, hx⟩ := σ.of_mem_scrambled scrambled
    have := (σ.near_inj (x := -1 - 2 * (σ.ℓ + i)) (y := x) (by omega)).1 e
    omega
  · exact σ.apart (-1 - 2 * (σ.ℓ + i)) (by omega) (by omega) e

open Classical in
/-- The entries of `X` at the places where mixing is allowed. -/
def mix (X : Matrix (ZMod E.n) (ZMod E.n) F2) : Matrix (ZMod E.n) (ZMod E.n) F2 :=
  .of fun a b => if σ.Mixes a b then X a b else 0

variable (X Y : Matrix (ZMod E.n) (ZMod E.n) F2)

theorem mix_add : σ.mix (X + Y) = σ.mix X + σ.mix Y := by
  ext a b
  by_cases h : σ.Mixes a b <;> simp [mix, h]

theorem mix_mul_mix : σ.mix X * σ.mix Y = 0 := by
  ext a c
  refine (Matrix.mul_apply ..).trans (sum_eq_zero fun b _ => ?_)
  by_cases h : σ.Mixes a b
  · simp [mix, h.not_mixes]
  · simp [mix, h]

theorem one_add_mix_mul : (1 + σ.mix X) * (1 + σ.mix Y) = 1 + (σ.mix X + σ.mix Y) := by
  simp only [mul_add, add_mul, mul_one, one_mul, mix_mul_mix, add_zero, add_assoc]

/-- The invertible matrix that mixes the rows. -/
def mixer : GL (ZMod E.n) F2 :=
  have : (1 + σ.mix X) * (1 + σ.mix X) = 1 := by rw [one_add_mix_mul, F2.module_add_self, add_zero]
  ⟨1 + σ.mix X, 1 + σ.mix X, this, this⟩

theorem mixer_add : σ.mixer (X + Y) = σ.mixer X * σ.mixer Y :=
  Units.ext ((congrArg (1 + ·) (σ.mix_add X Y)).trans (σ.one_add_mix_mul X Y).symm)

theorem mixer_mul_mixer_mul (L : GL (ZMod E.n) F2) : σ.mixer X * (σ.mixer X * L) = L := by
  rw [← mul_assoc, show σ.mixer X * σ.mixer X = 1 from Units.ext (σ.mixer X).val_inv, one_mul]

theorem mix_mulVec_congr {u v : Block E.n} (h : ∀ b, σ.Mixes a b → u b = v b) :
    (σ.mix X *ᵥ u) a = (σ.mix X *ᵥ v) a := by
  refine sum_congr rfl fun b _ => ?_
  by_cases hb : σ.Mixes a b <;> simp [mix, hb, h b]

theorem mix_mulVec_eq_zero {u : Block E.n} (h : ∀ b, σ.Mixes a b → u b = 0) : (σ.mix X *ᵥ u) a = 0 :=
  (σ.mix_mulVec_congr X (v := 0) h).trans (by rw [mulVec_zero]; rfl)

theorem mix_mulVec_single (t : F2) : σ.mix X *ᵥ Pi.single σ.j t = 0 :=
  funext fun _ => σ.mix_mulVec_eq_zero X fun _ h => Pi.single_eq_of_ne
    (fun e => h.not_mixes (c := σ.far 0) (.inr ⟨e, 0, by have := σ.three_le; omega, rfl⟩)) _

/-- On the scrambled positions, mixing adds a uniform linear function of the hashed ones. -/
theorem mix_mulVec_scrambled (ha : a ∈ σ.scrambled) (u : Block E.n) :
    (σ.mix X *ᵥ u) a = (X *ᵥ fun b => if b ∈ σ.hashed then u b else 0) a := by
  have : a ≠ σ.j := fun e => σ.j_notMem_scrambled (e ▸ ha)
  refine sum_congr rfl fun b _ => ?_
  by_cases hb : b ∈ σ.hashed <;> simp [mix, Mixes, ha, hb, this]

/-! ## The error that a wrong bit causes -/

/-- If the guess is right below `p` and wrong at `p`, then a block that is read with the depth `d` is misread at exactly
the first `d + 1` far positions. -/
theorem error_at_far {k κ u : Block E.n} (below : AgreeOn κ k σ.p (-11 * σ.ℓ) 0) (wrong : κ σ.p ≠ k σ.p) {d i : ℕ}
    (hd : d < 4 * σ.ℓ) (hi : i < 4 * σ.ℓ) (depth : Shows σ.scrambled (σ.pattern d) (reread k κ u)) :
    u (σ.far i) + reread k κ u (σ.far i) = if i ≤ d then 1 else 0 := by
  have := σ.three_le
  have same := chi_reread k κ u
  generalize reread k κ u = v at depth same
  have one (x : ℤ) : σ.near x + 1 = σ.near (x + 1) := by simp only [near]; push_cast; ring
  have two (x : ℤ) : σ.near x + 2 = σ.near (x + 2) := by simp only [near]; push_cast; ring
  have image (x : ℤ) (h : -11 * σ.ℓ ≤ x ∧ x < 0) : chi u (σ.near x) = chi v (σ.near x) :=
    (add_right_cancel ((congrFun same _).trans (congrArg (chi u _ + ·) (below x h.1 h.2).symm))).symm
  have even (m : ℕ) (hm : m ≤ 5 * σ.ℓ) : v (σ.near (-2 * m)) = if m = σ.ℓ + d + 1 then 1 else 0 := by
    rw [depth (mem_insert_of_mem (mem_image_of_mem _ (mem_range.2 (by omega)))), pattern]
    exact if_congr (by rw [σ.near_inj (by omega), σ.near_inj (by omega)]; omega) rfl rfl
  -- the error starts at `p - 1`, and the chain carries it down until the pattern shows a one
  suffices ∀ m ≤ 5 * σ.ℓ, u (σ.near (-1 - 2 * (m : ℕ))) + v (σ.near (-1 - 2 * m)) = if m ≤ σ.ℓ + d then 1 else 0 by
    simpa only [far, Nat.cast_add, add_le_add_iff_left] using this (σ.ℓ + i) (by omega)
  intro m hm
  induction m with
  | zero =>
    have top : v (σ.near 1) = 1 := (depth (mem_insert_self _ _)).trans (ite_eq_left (.inl rfl))
    have zero : v (σ.near 0) = 0 := (even 0 hm).trans (ite_eq_right (by omega))
    have stop : chi v (σ.near 0) = 0 := by rw [chi, one, zero_add, top, zero, CharTwo.add_self_eq_zero]; simp
    have differ := congrFun same (σ.near 0)
    have wrong : κ (σ.near 0) ≠ k (σ.near 0) := by simpa [near] using wrong
    change u (σ.near (-1)) + v (σ.near (-1)) = _
    rw [chi_chain u, chi_chain v, image (-1) (by omega), one, two, neg_add_cancel, show (-1 + 2 : ℤ) = 1 from rfl, top,
      stop, ite_eq_left (Nat.zero_le _)]
    rw [Pi.add_apply, Pi.add_apply, stop] at differ
    exact (by decide : ∀ a z b κ k : F2, 0 + κ = z + k → κ ≠ k → a + (z + 1) * b + (a + (0 + 1) * 1) = 1)
      _ _ _ _ _ differ wrong
  | succ m ih =>
    have ih := ih (by omega)
    have carry : ∀ a z b c : F2, a + (z + 1) * b + (a + (z + 1) * c) = (z + 1) * (b + c) := by decide
    rw [chi_chain u, chi_chain v, one, two, image _ (by omega), image _ (by omega), carry,
      show (-1 - 2 * (m + 1 : ℕ) + 2 : ℤ) = -1 - 2 * m by omega, ih]
    by_cases reached : m ≤ σ.ℓ + d
    · rw [chi, two, show (-1 - 2 * (m + 1 : ℕ) + 1 + 2 : ℤ) = -2 * m by omega, even m (by omega),
        show (-1 - 2 * (m + 1 : ℕ) + 1 : ℤ) = -2 * (m + 1 : ℕ) by omega, even _ hm, ite_eq_left reached,
        ite_eq_right (show m ≠ σ.ℓ + d + 1 by omega), mul_zero]
      split_ifs <;> first | rfl | omega
    · rw [ite_eq_right reached, ite_eq_right (by omega), mul_zero]

end Site

end CipherToDecoding.Search
