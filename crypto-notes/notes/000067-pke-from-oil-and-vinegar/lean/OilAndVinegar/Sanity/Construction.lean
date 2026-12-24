import OilAndVinegar.Background.Powers
import OilAndVinegar.Definitions.Construction
import OilAndVinegar.Sanity.Encryption
import Shared.Algebra.Counting.RandomMatrix
import Shared.LinearAlgebra.Rank

/-!
# Tests of the objects of the proof

Nothing here is used by the proofs. Suitable operators and mosaics exist without any assumption if the bounds on
shrinking and on rank are relaxed. Operators that forget their input are not suitable, and neither are mosaics without
noise.
-/

noncomputable section
namespace OilAndVinegar.Sanity
open Complexity Cryptography Filter Matrix
open Fintype (card)

variable {F : Type} [Field F] [Fintype F] {γ c₀ : ℝ}

/-! ## What needs no assumption -/

/-- The operator that keeps the first `t` rows of its input and multiplies them by `B`. -/
def oneProduct {s t : ℕ} (B : Matrix (Fin s) (Fin t) F) : Operator F (Fin s) (Fin t) :=
  fun i => if i = 0 then (of fun a b => if a.val = b.val then 1 else 0, B) else 0

/-- On `k` random inputs its outputs are uniform unless the `k t` rows that it keeps are dependent. -/
theorem oneProduct_close {s t k : ℕ} (le : t ≤ s) :
    Close ((card F : ℝ) ^ (k * t) / (card F : ℝ) ^ s)
      ((law (oneProduct (F := F) (s := s) (t := t))).bind fun f => examples k f.apply) (unif _) := by
  classical
  let rows (X : Fin k → Matrix (Fin s) (Fin s) F) : Matrix (Fin k × Fin t) (Fin s) F :=
    of fun p => X p.1 (p.2.castLE le)
  have apply (B : Matrix (Fin s) (Fin t) F) (X) (u i j) : (oneProduct B).apply (X u) i j = (rows X * B) (u, i) j := by
    have place (a : Fin s) : i.val = a.val ↔ i.castLE le = a := by simp [Fin.ext_iff]
    simp [Operator.apply, oneProduct, Fin.sum_univ_succ, mul_apply, rows, place]
  have uniform : law rows = unif (Fin k × Fin t → Fin s → F) :=
    law_eq_unif_of_additive (fun _ _ => rfl) fun R =>
      ⟨fun u a => if h : a.val < t then R (u, ⟨a, h⟩) else 0, by ext p j; simp [rows]⟩
  have real : ((law (oneProduct (F := F) (s := s) (t := t))).bind fun f => examples k f.apply) =
      (unif _).bind fun X : Fin k → _ => law fun B u => (X u, (oneProduct B).apply (X u)) :=
    Law.bind_comm (unif _) (unif _) fun B (X : Fin k → _) => .pure fun u => (X u, (oneProduct B).apply (X u))
  have ideal : unif (Fin k → Matrix (Fin s) (Fin s) F × Matrix (Fin t) (Fin t) F) =
      (unif _).bind fun X : Fin k → _ => law fun (Y : Fin k → _) u => (X u, Y u) := by
    rw [← law_prod fun (p : (Fin k → Matrix (Fin s) (Fin s) F) × (Fin k → Matrix (Fin t) (Fin t) F)) u => (p.1 u, p.2 u)]
    exact (law_eq_unif_of_inverse (fun x => (fun u => (x u).1, fun u => (x u).2)) (fun _ => rfl) fun _ => rfl).symm
  rw [real, ideal]
  refine (Close.of_bad _ (bad := fun X => ¬LinearIndependent F (rows X).row) fun X good => ?_).mono ?_
  · obtain ⟨R, inverse⟩ := rank_eq_card_height_iff_exists_right_inverse.1
      (rank_eq_card_height_iff_linearIndependent.2 (not_not.1 good))
    let stacked (Y : Fin k → Matrix (Fin t) (Fin t) F) : Matrix (Fin k × Fin t) (Fin t) F := of fun p => Y p.1 p.2
    have outputs : (law fun B u => (oneProduct B).apply (X u)) = unif (Fin k → Matrix (Fin t) (Fin t) F) := by
      refine law_eq_unif_of_additive (fun B B' => ?_) fun Y => ⟨R * stacked Y, ?_⟩
      · ext u i j
        simp [apply, Matrix.mul_add]
      · ext u i j
        rw [apply, ← Matrix.mul_assoc, inverse, Matrix.one_mul]
        rfl
    exact law_comp outputs fun Y u => (X u, Y u)
  · have bound := pr_not_linearIndependent_le (K := F) (ι := Fin k × Fin t) (V := Fin s → F)
    rw [← uniform] at bound
    exact bound.trans_eq (by simp)

variable [Coded F] [Bits F]

/-- **One random product is suitable, if it may shrink its input by more than the number of inputs.** -/
theorem oneProduct_suitable (γ_lt : γ < c₀) (γ_pos : 0 < γ) (c₀_le : c₀ ≤ 1) :
    ∃ ops : Operators F, ops.Suitable γ c₀ := by
  obtain ⟨t, ht, t_large, t_small⟩ :=
    exists_ptime_between (a := 1 - (γ + 2 * c₀) / 3) (b := 1 - (2 * γ + c₀) / 3) (by linarith) (by linarith)
  have large : ∀ᶠ s : ℕ in atTop, 6 * (s : ℝ) ^ (1 - c₀) ≤ t s := by growth
  have room : ∀ᶠ s : ℕ in atTop, 2 * (⌊(s : ℝ) ^ γ⌋₊ * t s) ≤ s := by growth
  refine ⟨⟨fun s => min (t s) s, fun s => min_le_right .., fun s => law oneProduct⟩, by polytime,
    samplableOver_iff.2 (by polytime), ?_, ?_⟩
  · filter_upwards [large, const_mul_le_self 1 t_small (by linarith)] with s large small
    exact large.trans (Nat.cast_le.2 (le_min le_rfl (by omega)))
  · have q : (1 : ℝ) < card F := by exact_mod_cast Fintype.one_lt_card
    have tiny : Negligible fun s : ℕ => 1 / (card F : ℝ) ^ (s / 2) := by
      refine negligible_def.2 fun c => ?_
      simp only [abs_div, abs_one, abs_pow, Nat.abs_cast]
      generalize (card F : ℝ) = q at *
      growth
    refine .of_close tiny.polynomially (room.mono fun s room => (oneProduct_close (min_le_right ..)).mono ?_)
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
    have := Nat.mul_le_mul_left ⌊(s : ℝ) ^ γ⌋₊ (min_le_left (t s) s)
    exact pow_le_pow_right₀ q.le (by omega)

/-- **Only the bound on the rank is hard to meet:** without it, one color and uniform noise are suitable. -/
theorem uniform_noise_suitable (γ_pos : 0 < γ) (c₀_neg : c₀ < 0) : ∃ M : Mosaics F, M.Suitable γ c₀ := by
  obtain ⟨m, hm, m_large, m_small⟩ := exists_ptime_between (a := 2.5 / γ) (b := 3 / γ) (by positivity) (by gcongr; norm_num)
  have large : ∀ᶠ ℓ : ℕ in atTop, 2 * (ℓ : ℝ) ^ 2 ≤ (m ℓ : ℝ) ^ γ := by
    have : ∀ᶠ ℓ : ℕ in atTop, 2 * (ℓ : ℝ) ^ 2 ≤ (ℓ : ℝ) ^ (2.5 : ℝ) := by growth
    filter_upwards [this, m_large] with ℓ h h'
    refine h.trans (le_of_eq_of_le ?_ (Real.rpow_le_rpow (by positivity) h' γ_pos.le))
    rw [← Real.rpow_mul ℓ.cast_nonneg, div_mul_cancel₀ _ γ_pos.ne']
  refine ⟨⟨m, fun _ => 1, fun _ _ _ => 0, fun _ => unif _⟩, ⟨hm.polyTime, by polytime, by polytime⟩,
    samplableOver_iff.2 (by polytime), large.and m_small, ?_, ?_, .of_eq fun ℓ => ?_⟩
  · simp only [Nat.cast_one]
    growth
  · have gain : ∀ᶠ ℓ : ℕ in atTop, 4 < (ℓ : ℝ) ^ (-c₀) := by growth
    filter_upwards [gain, m_large, eventually_gt_atTop 0] with ℓ gain m_large ℓ_pos E _
    have one : (1 : ℝ) ≤ ℓ := by exact_mod_cast ℓ_pos
    have grid : (1 : ℝ) ≤ m ℓ := (Real.one_le_rpow one (by positivity)).trans m_large
    have rank : (E.rank : ℝ) ≤ ℓ * m ℓ := by exact_mod_cast E.rank_le_card_width.trans_eq (by simp)
    have more : (ℓ : ℝ) ^ (-c₀) ≤ (ℓ * m ℓ : ℝ) ^ (-c₀) := Real.rpow_le_rpow (by positivity) (by nlinarith) (by linarith)
    rw [sub_eq_add_neg, Real.rpow_add (by positivity), Real.rpow_one]
    nlinarith [mul_pos (zero_lt_one.trans_le one) (zero_lt_one.trans_le grid)]
  · exact (Law.bind_congr _ fun Y => law_add_left _).trans (Law.bind_const ..)

/-! ## Broken objects -/

variable [Faithful F]

/-- **The operator with the key zero does not look random.** -/
theorem zero_operator_fails {ops : Operators F} (zero : ∀ s, ops.keys s = .pure 0) (γ_pos : 0 < γ) :
    ¬ops.Suitable γ c₀ := fun suitable => by
  classical
  refine not_looksRandom (2 * len F) ?_ suitable.look_random
  filter_upwards [suitable.shrink_little, eventually_gt_atTop 0] with s shrink s_pos
  have one : (1 : ℝ) ≤ s := by exact_mod_cast s_pos
  let u : Fin ⌊(s : ℝ) ^ γ⌋₊ := ⟨0, Nat.floor_pos.2 (Real.one_le_rpow one γ_pos.le)⟩
  let i : Fin (ops.t s) := ⟨0, Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) shrink)⟩
  refine ⟨fun x => if (x u).2 i i = 0 then 1 else 0, ?_, ?_, ?_⟩
  · simpa using HasCirc.eqTest (s := 0) (t := 0) (g := fun _ => (0 : F))
      (f := fun x : Fin ⌊(s : ℝ) ^ γ⌋₊ → Matrix (Fin s) (Fin s) F × Matrix (Fin (ops.t s)) (Fin (ops.t s)) F =>
        (x u).2 i i) (IsProj.hasCirc (by fun_prop)) (IsProj.const 0).hasCirc
  · simp [zero, examples, Operator.apply]
  · simpa using pr_eq_zero_le_half F
      (f := fun x : Fin ⌊(s : ℝ) ^ γ⌋₊ → Matrix (Fin s) (Fin s) F × Matrix (Fin (ops.t s)) (Fin (ops.t s)) F =>
        (x u).2 i i) (fun _ _ => rfl) fun y => ⟨fun _ => (0, .of fun _ _ => y), rfl⟩

/-- **A mosaic without noise does not look random,** since the grid has more places on its diagonal than there are
colors. -/
theorem bare_mosaic_fails {M : Mosaics F} (bare : ∀ ℓ, M.noise ℓ = .pure 0) (γ_pos : 0 < γ) (γ_le : γ ≤ 1) :
    ¬M.Suitable γ c₀ := fun suitable => by
  classical
  refine not_looksRandom (2 * len F) ?_ suitable.look_random
  filter_upwards [suitable.large_grid, suitable.few_colors, eventually_gt_atTop 0] with ℓ ⟨large, _⟩ few ℓ_pos
  have one : (1 : ℝ) ≤ ℓ := by exact_mod_cast ℓ_pos
  have fewer : M.colors ℓ < M.grid ℓ := by
    have colors : (M.colors ℓ : ℝ) ≤ ℓ := few.trans (by simpa using Real.rpow_le_rpow_of_exponent_le one γ_le)
    have grid : (M.grid ℓ : ℝ) ^ γ ≤ M.grid ℓ := by
      rcases (M.grid ℓ).eq_zero_or_pos with zero | positive
      · simp [zero, γ_pos.ne']
      · simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast positive : (1 : ℝ) ≤ M.grid ℓ) γ_le
    exact_mod_cast (by nlinarith : (M.colors ℓ : ℝ) < M.grid ℓ)
  obtain ⟨a, b, ne, same⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun a => M.pattern ℓ a a) (by simpa using fewer)
  let i : Fin ℓ := ⟨0, ℓ_pos⟩
  refine ⟨fun U => if U (i, a) (i, a) = U (i, b) (i, b) then 1 else 0, ?_, ?_, ?_⟩
  · simpa using HasCirc.eqTest (s := 0) (t := 0) (f := fun U : Tiled F (Fin ℓ) (Fin (M.grid ℓ)) => U (i, a) (i, a))
      (g := fun U => U (i, b) (i, b)) (IsProj.hasCirc (by fun_prop)) (IsProj.hasCirc (by fun_prop))
  · simp [bare, mosaic, same, Law.pr_pure]
  · simpa [sub_eq_zero] using pr_eq_zero_le_half F
      (f := fun U : Tiled F (Fin ℓ) (Fin (M.grid ℓ)) => U (i, a) (i, a) - U (i, b) (i, b))
      (fun _ _ => by simp only [Matrix.add_apply, add_sub_add_comm])
      fun y => ⟨.single (i, a) (i, a) y, by simp [ne]⟩

end OilAndVinegar.Sanity
