import RandomizedEncodings.Junk.Computes
import RandomizedEncodings.Junk.Typical
import RandomizedEncodings.Labels.Definitions
import Shared.LinearAlgebra.RankNormalForm

/-!
# Shrinking the junk (the first half of Lemma 8.5)

A family that represents `v` computes it with all but a fraction `1 / r` of the space being junk. Choose a basis that
extends a basis of the junk, and call the other basis vectors clean. In a large tensor power nearly every product of
basis vectors has between `θ` and `2 θ` clean factors, and the span of the other products is the new junk space.

The paper holds a majority vote among the clean factors. Since the matrix kills the junk, the plain vote with the
threshold `θ` does the same job.
-/

noncomputable section

namespace RandomizedEncodings.Junk

open Complexity Finset Matrix

variable {Y Ω : Type} [Fintype Ω] [DecidableEq Ω] {q : Ω → Y → F2} {r : ℕ} {v : Y → F2}

/-- In the basis of the columns of `Ψ`, with the coordinates `Φ`, the matrix `H` multiplies the coordinates in `clean`
by `c`, and it kills the other basis vectors. -/
structure ActsAs (Φ Ψ : Matrix Ω Ω F2) (clean : Finset Ω) (H : Matrix Ω Ω F2) (c : F2) : Prop where
  rows : ∀ i ∈ clean, ∀ j, (Φ * H) i j = c * Φ i j
  columns : ∀ j ∉ clean, ∀ i, (H * Ψ) i j = 0

/-- One factor: if `B Δ A = v`, then `H = Δ A B` computes `v` modulo the kernel of `B`. -/
theorem exists_actsAs (h : Represents q r v) (hr : 1 ≤ r) :
    ∃ (Φ Ψ : Matrix Ω Ω F2) (clean : Finset Ω) (H : Y → Matrix Ω Ω F2),
      Φ * Ψ = 1 ∧ Fintype.card Ω ≤ r * #clean ∧ IsLocal q H ∧ ∀ y, ActsAs Φ Ψ clean (H y) (v y) := by
  by_cases zero : ∀ y, v y = 0
  · exact ⟨1, 1, univ, fun _ => 0, mul_one 1, Nat.le_mul_of_pos_left _ hr, .const 0, fun y => ⟨by simp [zero], by simp⟩⟩
  obtain ⟨y₁, hy₁⟩ := not_forall.1 zero
  obtain ⟨s, A, B, hs, h⟩ := h
  replace h (y : Y) : B * diagonal (fun ω => q ω y) * A = v y • 1 := by convert h y
  have full : B.rank = Fintype.card (Fin s) := rank_eq_card_height_iff_exists_right_inverse.2
    ⟨diagonal (fun ω => q ω y₁) * A, by rw [← Matrix.mul_assoc, h, F2.eq_one_of_ne_zero hy₁, one_smul]⟩
  -- The rows of `B` are some of the rows of an invertible matrix.
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (full.ge.trans B.rank_le_card_width)
  obtain ⟨Φ, hΦ⟩ := exists_eq_mul_unit_of_rank_eq_height (A := (1 : Matrix Ω Ω F2).submatrix e id)
    (rank_eq_card_height_iff_exists_right_inverse.2 ⟨_, submatrix_mul_submatrix_eq_one (mul_one 1) e.injective⟩) full
  have row (i : Fin s) (j : Ω) : Φ.val (e i) j = B i j := by simp [hΦ, Matrix.mul_apply, Matrix.one_apply]
  have row_mul (M : Matrix Ω Ω F2) (i : Fin s) (j : Ω) : (Φ.val * M) (e i) j = (B * M) i j := by
    simp only [Matrix.mul_apply, row]
  refine ⟨Φ.val, Φ.inv, univ.map e, fun y => diagonal (fun ω => q ω y) * A * B, Φ.val_inv, by simpa using hs,
    (IsLocal.mul_const (fun ω j y y' h => by simp [diagonal_apply, h]) A).mul_const B, fun y => ⟨?_, ?_⟩⟩
  · intro _ hi j
    obtain ⟨i, -, rfl⟩ := mem_map.1 hi
    rw [row_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h, row]
    simp
  · intro j hj ω
    rw [Matrix.mul_assoc _ B, Matrix.mul_apply]
    refine sum_eq_zero fun i _ => ?_
    rw [← row_mul, Φ.val_inv, one_apply_ne fun h => hj (mem_map.2 ⟨i, mem_univ i, h⟩), mul_zero]

/-- Between typical products the vote is right. For a vote to pass wrongly, `θ` clean factors must turn into junk, which
no typical product can afford. -/
theorem ActsAs.vote {Φ Ψ H : Matrix Ω Ω F2} {clean : Finset Ω} {c : F2} (h : ActsAs Φ Ψ clean H c) (hΦ : Φ * Ψ = 1)
    {a θ : ℕ} {x x' : Fin a → Ω} (hx : θ ≤ #{l | x l ∈ clean}) (hx' : #{l | x' l ∈ clean} < 2 * θ) :
    ((tensor fun _ : Fin a => Φ) * vote θ (fun _ : Fin a => H) * tensor fun _ : Fin a => Ψ) x x' =
      if x = x' then c else 0 := by
  rcases F2.eq_zero_or_one c with rfl | rfl
  · simp only [Junk.vote, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, ite_self]
    refine sum_eq_zero fun T hT => ?_
    rw [outcome, tensor_mul, tensor_mul, tensor_apply]
    by_contra nonzero
    have factor (l : Fin a) : (Φ * (if l ∈ T then H else 1 - H) * Ψ) (x l) (x' l) ≠ 0 :=
      fun zero => nonzero (prod_eq_zero (mem_univ l) zero)
    have dead {i : Ω} (hi : i ∈ clean) (j : Ω) : (Φ * H * Ψ) i j = 0 := by
      rw [Matrix.mul_apply]; simp [h.rows i hi]
    have voters_turn : Disjoint T (univ.filter (x · ∈ clean)) := disjoint_left.2 fun l hl hxl =>
      factor l (by rw [ite_eq_left hl, dead (mem_filter.1 hxl).2])
    have were_clean : T ∪ univ.filter (x · ∈ clean) ⊆ univ.filter (x' · ∈ clean) := fun l hl => by
      rw [mem_filter]
      refine ⟨mem_univ l, by_contra fun junk => factor l ?_⟩
      split_ifs with hlT
      · rw [Matrix.mul_assoc, Matrix.mul_apply]; simp [h.columns _ junk]
      · have hxl : x l ∈ clean := by simpa [hlT] using hl
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hΦ, Matrix.sub_apply, dead hxl,
          one_apply_ne fun e : x l = x' l => junk (e ▸ hxl), sub_zero]
    have := card_le_card were_clean
    rw [card_union_of_disjoint voters_turn] at this
    have := (mem_filter.1 hT).2
    omega
  · have fixed := vote_yes (Φ := fun _ => Φ) (N := fun _ => H) (x := x) {l | x l ∈ clean}
      (fun l hl j => by rw [h.rows _ (mem_filter.1 hl).2, one_mul]) hx
    rw [Matrix.mul_apply]
    simp only [fixed]
    rw [← Matrix.mul_apply, tensor_mul, hΦ, tensor_one, Matrix.one_apply]

/-- A vote among `8 r² t` factors leaves a fraction `2 / 2 ^ t` of junk. -/
theorem shrink [Nonempty Ω] (h : Represents q r v) (hr : 1 ≤ r) {a t : ℕ} (ha : 8 * r ^ 2 * t ≤ a) :
    ComputesWithJunk (fun (ω : Fin a → Ω) y l => q (ω l) y) (2 / 2 ^ t) {v} := by
  obtain ⟨Φ, Ψ, clean, H, hΦ, hclean, hlocal, hH⟩ := exists_actsAs h hr
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  obtain ⟨p, hp⟩ : ∃ p : ℝ, #clean / Fintype.card Ω = p := ⟨_, rfl⟩
  have margin : (a : ℝ) * (1 / r) ≤ a * p := by
    refine mul_le_mul_of_nonneg_left ?_ a.cast_nonneg
    rw [← hp, div_le_div_iff₀ hr' (by exact_mod_cast Fintype.card_pos), one_mul, mul_comm]
    exact_mod_cast hclean
  let θ := ⌈3 / 4 * (a * p)⌉₊
  let Typical (x : Fin a → Ω) : Prop := θ ≤ #{l | x l ∈ clean} ∧ #{l | x l ∈ clean} < 2 * θ
  have few : (#{x | ¬Typical x} : ℝ) ≤ 2 / 2 ^ t * Fintype.card Ω ^ a := by
    refine card_atypical_le (p := p) (ε := 1 / r / 4) (fun _ ω => ω ∈ clean) Typical (fun _ => by simpa using hp)
      (by positivity) ?_ fun x low high => ⟨Nat.ceil_le.2 (by linarith), ?_⟩
    · calc (t : ℝ) = 2 * (8 * r ^ 2 * t) * (1 / r / 4) ^ 2 := by field_simp; ring
        _ ≤ _ := by gcongr; exact_mod_cast ha
    · have : 3 / 4 * (a * p) ≤ θ := Nat.le_ceil _
      have : (0 : ℝ) ≤ a * (1 / r) := by positivity
      exact_mod_cast (by linarith : (#{l | x l ∈ clean} : ℝ) < 2 * θ)
  have inverse : (tensor fun _ : Fin a => Φ) * (tensor fun _ => Ψ) = 1 := by rw [tensor_mul, hΦ, tensor_one]
  refine .of_matrix (submatrix_mul_submatrix_eq_one inverse (Subtype.val_injective (p := Typical))) ?_ ?_
  · have total : (#{x | Typical x} : ℝ) + #{x | ¬Typical x} = Fintype.card (Fin a → Ω) := by
      exact_mod_cast card_filter_add_card_filter_not (s := univ) Typical
    rw [Fintype.card_subtype]
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at total ⊢
    linarith
  · rintro _ rfl
    refine ⟨_, (IsLocal.vote (fun _ : Fin a => hlocal) θ).mul_const
      ((tensor fun _ => Ψ).submatrix id (Subtype.val (p := Typical))), fun y => ?_⟩
    ext x x'
    rw [← Matrix.mul_assoc]
    exact ((hH y).vote hΦ x.2.1 x'.2.2).trans (by simp [Matrix.one_apply, Subtype.ext_iff])

end RandomizedEncodings.Junk
