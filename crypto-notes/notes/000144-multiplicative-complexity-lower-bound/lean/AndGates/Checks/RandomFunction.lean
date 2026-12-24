import AndGates.Background.RandomLinearMaps
import AndGates.Statements
import Shared.LinearAlgebra.GrowthTactic
import Shared.Probability.Concentration.Hoeffding
import Shared.Probability.Fourier.Cube

/-!
# A random function is a non-malleable extractor

This shows that the assumed theorem of Li and Zhong asks for nothing impossible. Its whole difficulty is in making the
function explicit.

An affine map without fixed points exchanges a hyperplane with its complement. So the values of a random function on one
of the two halves are independent of its values on the images of these points. Hoeffding's inequality applies to each half,
and a union bound covers all subspaces and maps.
-/

namespace AndGates

open Complexity Filter Finset Module Real

namespace RandomFunction

variable {n : ℕ}

/-- An affine map without fixed points flips some linear form. -/
theorem exists_flipped_form {T : Vec n →ᵃ[𝔽₂] Vec n} (free : ∀ x, T x ≠ x) : ∃ l : Dual 𝔽₂ (Vec n), ∀ x, l (T x) ≠ l x := by
  have parts (x) : T x = T.linear x + T 0 := congrFun T.decomp x
  obtain ⟨l, one, zero⟩ := Submodule.exists_dual_eq_one_of_notMem (S := LinearMap.range (.id - T.linear)) (v := T 0)
    fun ⟨x, hx⟩ => free x (by simp [parts x, ← hx])
  refine ⟨l, fun x => ?_⟩
  have : l x = l (T.linear x) := by simpa [sub_eq_zero] using zero _ ⟨x, rfl⟩
  simp [parts x, this, one]

/-- Hoeffding's inequality for the signs of a random function on `S`, with weights that depend on its values outside `S`. -/
theorem pr_large_sum {X : Type} [Fintype X] (S : Finset X) {T : X → X} (outside : ∀ y ∈ S, T y ∉ S) {φ : 𝔽₂ → ℝ}
    (bounded : ∀ b, |φ b| ≤ 1) {t v : ℝ} (ht : 0 ≤ t) (hv : #S ≤ v) :
    ((unif (X → 𝔽₂)).pr fun f => t ≤ |∑ y ∈ S, bitSign (f y) * φ (f (T y))|) ≤ 2 * exp (-(t ^ 2 / (2 * v))) := by
  classical
  -- Choose the values outside `S` first.
  rw [unif_pi, ← Law.pi_resample _ (· ∈ S), Law.pr_bind]
  refine Law.ex_le_const _ fun g => le_of_eq_of_le ?_ (Law.hoeffding_centered_abs (μ := fun _ => unif 𝔽₂) (S := S)
    (X := fun y b => bitSign b * φ (g (T y))) (c := 1) (by simp [ex_unif_F2]) (by simp [abs_mul, bounded]) (by simpa) ht)
  rw [Law.pr_map]
  exact Law.pr_congr _ fun f => by simp +contextual [outside]

/-- For one subspace and one affine map, a random function is very likely to fool a given test `E`. -/
theorem pr_test_fails (F : AffineSubspace 𝔽₂ (Vec n)) [Nonempty F] {T : Vec n → Vec n} {l : Vec n → 𝔽₂}
    (flips : ∀ y, l (T y) ≠ l y) (E : 𝔽₂ × 𝔽₂ → Prop) {ε : ℝ} (hε : 0 ≤ ε) :
    ((unif (Vec n → 𝔽₂)).pr fun f => ε < |(law fun x : F => (f x, f (T x))).pr E -
      ((unif 𝔽₂).prod (law fun x : F => f (T x))).pr E|) ≤ 4 * exp (-(ε ^ 2 * Nat.card F / 8)) := by
  classical
  have pos : (0 : ℝ) < Nat.card F := Nat.cast_pos.2 Nat.card_pos
  let points : Finset (Vec n) := (univ : Finset F).map (.subtype _)
  obtain ⟨φ, bounded, hφ⟩ : ∃ φ : 𝔽₂ → ℝ, (∀ b, |φ b| ≤ 1) ∧
      ∀ a b, (if E (a, b) then 1 else 0) - (unif 𝔽₂).ex (fun a => if E (a, b) then 1 else 0) = bitSign a * φ b := by
    refine ⟨fun b => ((if E (0, b) then 1 else 0) - if E (1, b) then 1 else 0) / 2, fun b => ?_, fun a b => ?_⟩
    · dsimp only
      split_ifs <;> norm_num [abs_le]
    · obtain rfl | rfl := F2.eq_zero_or_one a <;> simp only [ex_unif_F2, bitSign_zero, bitSign_one] <;> ring
  -- The advantage of the test is a weighted mean of the signs of `f` on the subspace. We split it by the value of `l`.
  let half (b : 𝔽₂) (f : Vec n → 𝔽₂) : ℝ := ∑ y ∈ points with l y = b, bitSign (f y) * φ (f (T y))
  have advantage (f : Vec n → 𝔽₂) : (law fun x : F => (f x, f (T x))).pr E -
      ((unif 𝔽₂).prod (law fun x : F => f (T x))).pr E = (half 0 f + half 1 f) / Nat.card F := by
    rw [← F2.sum_univ (half · f), sum_fiberwise, Law.pr_eq, Law.pr_eq, Law.ex_prod, Law.ex_comm]
    simp only [law, Law.ex_map, ← Law.ex_sub, hφ]
    simp [ex_unif, points]
  have each (b) :
      ((unif (Vec n → 𝔽₂)).pr fun f => ε * Nat.card F / 2 ≤ |half b f|) ≤ 2 * exp (-(ε ^ 2 * Nat.card F / 8)) := by
    refine (pr_large_sum _ (by grind) bounded (v := Nat.card F) (by positivity) ?_).trans_eq ?_
    · exact Nat.cast_le.2 ((card_filter_le ..).trans (by simp [points]))
    · congr 3
      field_simp
      ring
  refine (Law.pr_mono _ fun f large => ?_).trans ((Law.pr_exists_le_card_mul_const _ each).trans_eq (by simp; ring))
  rw [advantage, abs_div, abs_of_pos pos, lt_div_iff₀ pos] at large
  by_contra! small
  linarith [small 0, small 1, abs_add_le (half 0 f) (half 1 f)]

end RandomFunction

open RandomFunction in
theorem extractors_exist : ExtractorsExist := by
  classical
  intro ε hε
  have large : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (2 * n ^ 2 + 2 * n + 4) * (4 * exp (-(ε ^ 2 * n ^ 3 / 8))) < 1 := by growth
  filter_upwards [large, eventually_gt_atTop 0] with n large pos
  -- A case consists of an affine subspace, given by a point and its directions, an affine map and a test.
  let Case := Vec n × Submodule 𝔽₂ (Vec n) × (Vec n →ᵃ[𝔽₂] Vec n) × (𝔽₂ × 𝔽₂ → Prop)
  let Fails : Case → (Vec n → 𝔽₂) → Prop := fun (p, U, T, E) f =>
    let F := AffineSubspace.mk' p U
    3 * logb 2 n ≤ finrank 𝔽₂ F.direction ∧ (∀ x, T x ≠ x) ∧
      ε < |(law fun x : F => (f x, f (T x))).pr E - ((unif 𝔽₂).prod (law fun x : F => f (T x))).pr E|
  have each : ∀ i, (unif (Vec n → 𝔽₂)).pr (Fails i) ≤ 4 * exp (-(ε ^ 2 * n ^ 3 / 8)) := by
    rintro ⟨p, U, T, E⟩
    obtain zero | possible := le_or_gt ((unif (Vec n → 𝔽₂)).pr (Fails (p, U, T, E))) 0
    · exact zero.trans (by positivity)
    obtain ⟨-, dim, free, -⟩ := Law.exists_of_pr_pos _ possible
    obtain ⟨l, flips⟩ := exists_flipped_form free
    refine (Law.pr_mono _ fun f h => h.2.2).trans ((pr_test_fails (.mk' p U) flips E hε.le).trans ?_)
    gcongr
    rw [← Nat.card_congr (Equiv.vaddConst (Classical.arbitrary (AffineSubspace.mk' p U))), card_submodule, Nat.cast_pow,
      Nat.cast_ofNat, ← logb_le_iff_le_pow one_lt_two (by positivity), logb_pow]
    exact_mod_cast dim
  have few : Nat.card Case ≤ 2 ^ (2 * n ^ 2 + 2 * n + 4) := by
    simp only [Case, Nat.card_prod]
    grw [card_subspaces_le, natCard_eq_pow_finrank (K := 𝔽₂) (V := Vec n →ᵃ[𝔽₂] Vec n), AffineMap.finrank_eq]
    exact le_of_eq (by simp; ring)
  have : Finite (Vec n →ᵃ[𝔽₂] Vec n) := DFunLike.finite _
  obtain ⟨f, -, good⟩ := Law.exists_not_of_pr_lt_one _ <|
    (union_bound _ each).trans_lt (lt_of_le_of_lt (by gcongr; exact_mod_cast few) large)
  refine ⟨f, fun F ⟨p, hp⟩ dim T free E => ?_⟩
  obtain ⟨U, rfl⟩ : ∃ U, AffineSubspace.mk' p U = F := ⟨_, F.mk'_eq hp⟩
  exact not_lt.1 fun far => good ⟨(p, U, T, E), dim, free, far⟩

end AndGates
