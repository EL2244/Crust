import DualDistance.Explicit
import LinearLength.Background.LocalCodes
import LinearLength.Cited.Systems
import Tanner.Girth.Hereditary

/-!
# The unrolled plane (Section 5.1)

If the three directions lie in a plane, there are about `(3 / 4) ρ ^ 2 M` multipliers of local rate `ρ`, where a cube
has only `ρ ^ 3 M`. Note 000037 on dual distance unrolls such a plane into expanders (its Remark 5.3) and counts their
multipliers (its Proposition 5.2). The field has `r ^ 2` elements, the equations around each unknown are the `r ^ 3`
points of a Hermitian curve, and the counterpart of degree for a function on the curve is its *weight*.

What we add is that the functions of bounded weight form a code of uniform rate, and a bound on that rate.
-/

noncomputable section

namespace LinearLength.Plane
open Filter Finset Hypergraph
open DualDistance (Curve SquareField)
open DualDistance.Explicit (Unrolled depth move exists_explicit sparse polynomiallyExpanding lowWeight le_dim_lowWeight)

variable {F : Type} [Field F] [Fintype F] {r m : ℕ} [SquareField F r]

/-! ## The local code -/

variable (F r) in
/-- The functions of weight at most `w` on the curve. -/
abbrev localCode (w : ℕ) : LinearCode F (Curve F r) := Curve.weight F r w

/-- A nonzero function of weight at most `w` has at most `w` zeros, which bounds the dimension as for polynomials. -/
theorem dim_localCode_le (w : ℕ) : (localCode F r w).dim ≤ w + 1 := by
  classical
  obtain ⟨I, -, size, all_values, -⟩ := exists_information_set (localCode F r w) univ
  rw [← restricted_univ (localCode F r w), ← size]
  obtain rfl | ⟨p, hp⟩ := I.eq_empty_or_nonempty
  · simp
  obtain ⟨f, light, values⟩ := all_values (Pi.single p 1)
  have few_zeros := Curve.card_zeros_le light fun zero => by simpa [zero] using values p hp
  have zeros : I.erase p ⊆ ({x | f x = 0} : Finset _) := fun x hx => by
    simp [values x (mem_of_mem_erase hx), ne_of_mem_erase hx]
  rw [← card_erase_add_one hp]
  exact Nat.succ_le_succ ((card_le_card zeros).trans few_zeros)

open DualDistance.Filtration in
/-- The curve is a group, and left translation preserves weight, because it adds lighter terms to each coordinate. -/
theorem translate_mem_localCode {w : ℕ} {f : Curve F r → F} (light : f ∈ localCode F r w) (a : Curve F r) :
    (fun p => f (a * p)) ∈ localCode F r w := by
  let weight := Curve.weight F r
  have first : (fun p => (a * p).t) ∈ weight r := add_mem (weight.algebraMap_mem a.t (by omega)) left_mem_ofPair
  have second : (fun p => (a * p).w) ∈ weight (r + 1) :=
    add_mem (add_mem (weight.algebraMap_mem a.w (by omega)) right_mem_ofPair)
      (Submodule.smul_mem _ (a.t ^ r) (weight.mono left_mem_ofPair (by omega)))
  have monomials : localCode F r w ≤ (localCode F r w).comap (LinearMap.funLeft F F (a * ·)) :=
    ofPair_le fun i j light => weight.mul_mem_of_le (weight.pow_mem first i) (weight.pow_mem second j) (by linarith)
  exact monomials light

/-- A code whose automorphisms are transitive on the positions has uniform rate. -/
theorem hasUniformRate_localCode (w : ℕ) : HasUniformRate (localCode F r w) univ (localCode F r w).rate := by
  refine ⟨(div_mul_cancel₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)).symm, fun S _ => ?_⟩
  rw [dim_restricted]
  exact Tanner.hasHereditaryRate_of_invariant (fun _ => translate_mem_localCode) le_rfl S

/-- After unrolling, degree `c` along the lines of the plane becomes this weight around each unknown. -/
def weightBound (r c : ℕ) : ℕ := r * c + 3 * r * (r + 1)

/-- The local rate is `c / r ^ 2 + O(1 / r)`. So if `r` is large, and we round `ρ₀ r ^ 2` up to an even `c`, then it
stays below `ρ₁`. -/
theorem exists_even_degree {ρ₀ ρ₁ : ℝ} (nonneg : 0 ≤ ρ₀) (half : ρ₁ ≤ 1 / 2) (large : 9 ≤ (ρ₁ - ρ₀) * r) :
    ∃ c : ℕ, Even c ∧ 2 * c ≤ r ^ 2 ∧ ρ₀ ≤ c / r ^ 2 ∧ (localCode F r (weightBound r c)).rate < ρ₁ := by
  have one : (1 : ℝ) ≤ r := Nat.one_le_cast.2 (one_le_two.trans (SquareField.two_le F))
  have pos : (0 : ℝ) < r := one_pos.trans_le one
  obtain ⟨b, above, below⟩ : ∃ b : ℕ, ρ₀ * r ^ 2 / 2 ≤ b ∧ b < ρ₀ * r ^ 2 / 2 + 1 :=
    ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  have square : (r : ℝ) ≤ r * r := le_mul_of_one_le_right pos.le one
  have light : r * (2 * b) + 3 * r * (r + 1) + 1 < ρ₁ * r ^ 3 := by
    linarith [mul_lt_mul_of_pos_left below pos, mul_le_mul_of_nonneg_left large (sq_nonneg (r : ℝ))]
  have small : (2 * (2 * b) : ℝ) ≤ r ^ 2 :=
    le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_right half (pow_pos pos 3).le]) pos
  refine ⟨2 * b, even_two_mul b, mod_cast small, (le_div_iff₀ (by positivity)).2 (by push_cast; linarith), ?_⟩
  rw [LinearCode.rate, Curve.card, Nat.cast_pow, div_lt_iff₀ (by positivity)]
  exact lt_of_le_of_lt (mod_cast dim_localCode_le (weightBound r (2 * b))) light

/-! ## The expanders and their multipliers -/

theorem hasArity (S : Unrolled F r m) : S.HasArity 3 := S.hasArity

/-- The triples of the unrolled plane. -/
abbrev triples (S : Unrolled F r m) : Triples := ofSystem (hasArity S)

/-- Remark 5.3 of the note on dual distance. -/
theorem exists_areExpanders (S : ∀ n, Unrolled F r (depth n)) :
    ∃ D, ∃ δ > (0 : ℝ), AreExpanders (fun n => triples (S n)) D (· ^ δ) := by
  obtain ⟨D, stars⟩ := (sparse S).bounded_stars
  obtain ⟨δ, pos, expanding⟩ := polynomiallyExpanding S (α := 1.55) (by norm_num)
  refine ⟨D, δ, pos, tendsto_atTop_mono (by simpa using (sparse S).grows) tendsto_id, .of_forall fun n => ?_⟩
  exact ⟨degreeAtMost_ofSystem _ (stars n), (expands_ofSystem _ (expanding n)).mono le_rfl <|
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.2 (N_ofSystem_le _)) pos.le⟩

/-- The equations around an unknown are the points of a copy of the curve, on which every multiplier has low weight. -/
theorem exists_curve_around (S : Unrolled F r m) (c : ℕ) (v : Fin S.N) :
    ∃ around : Curve F r ↪ Fin S.M, (triples S).edgesAt v = univ.map around ∧
      ∀ β ∈ lowWeight S c, β ∘ around ∈ localCode F r (weightBound r c) := by
  obtain ⟨d, g, rfl⟩ := S.exists_var v
  refine ⟨⟨fun p => S.equation.symm (g * move F r m d p),
    fun _ _ same => S.injective d (mul_left_cancel (S.equation.symm.injective same))⟩, ?_, fun β light => light d g⟩
  ext e
  rw [edgesAt_ofSystem, S.mem_star, Finset.mem_map]
  exact exists_congr fun p => S.equation.symm_apply_eq.symm.trans (and_iff_right (mem_univ p)).symm

/-- Proposition 5.2 of the note on dual distance, in the form that the test at low noise needs. -/
theorem exists_localCodes (S : Unrolled F r m) {c : ℕ} (even : Even c) (small : 2 * c ≤ r ^ 2) {γ : ℝ}
    (rate : γ ≤ 3 / 4 * (c / r ^ 2 : ℝ) ^ 2) :
    ∃ L, (triples S).HasLocalCodes (lowWeight S c) L γ (localCode F r (weightBound r c)).rate := by
  have many : γ * (triples S).M ≤ (lowWeight S c).dim := by
    rw [M_ofSystem]
    exact (mul_le_mul_of_nonneg_right rate S.M.cast_nonneg).trans (le_dim_lowWeight S even small)
  choose around edges light using exists_curve_around S c
  choose L contained uniform using fun v => (hasUniformRate_localCode _).exists_localCode (around v) (light v)
  exact ⟨L, many, fun v => edges v ▸ contained v, fun v => edges v ▸ uniform v⟩

/-- **The plane has many multipliers.** There are expanders with `(3 / 4) ρ₀ ^ 2 M` multipliers, whose local codes have
a uniform rate that exceeds `ρ₀` by as little as we like. -/
theorem exists_expanders_with_localCodes {ρ₀ ρ₁ : ℝ} (nonneg : 0 ≤ ρ₀) (gap : ρ₀ < ρ₁) (half : ρ₁ ≤ 1 / 2) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : CharP F 2) (H : ℕ → Triples) (D : ℕ), ∃ δ > (0 : ℝ), ∃ ρ < ρ₁,
      AreExpanders H D (· ^ δ) ∧ (∀ m, Fintype.card (H m).Unknown ≤ (H m).M) ∧
      ∀ m, ∃ (T : LinearCode F (H m).Edge) (L : _), (H m).HasLocalCodes T L (3 / 4 * ρ₀ ^ 2) ρ := by
  obtain ⟨r, large, F, _, _, _⟩ := DualDistance.exists_squareField ⌈9 / (ρ₁ - ρ₀)⌉₊
  obtain ⟨c, even, small, many, rate⟩ :=
    exists_even_degree (F := F) nonneg half ((div_le_iff₀' (sub_pos.2 gap)).1 (Nat.ceil_le.1 large))
  obtain ⟨S, -⟩ := exists_explicit F r
  obtain ⟨D, δ, pos, expanders⟩ := exists_areExpanders S
  obtain ⟨_, linear⟩ := (sparse S).linear_size
  exact ⟨F, _, ‹_›, inferInstance, _, D, δ, pos, _, rate, expanders, fun m => by simpa using (linear m).1,
    fun m => ⟨_, exists_localCodes (S m) even small (by gcongr)⟩⟩

end LinearLength.Plane
