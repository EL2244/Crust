import DepthThree.Correlation
import Shared.LinearAlgebra.Subspaces
import Shared.Probability.Fourier.Binary

/-!
# A random block-diagonal form is balanced on a given set (Section 9)

The `T`-th moment of the correlation is at most the probability that, for `T` random points written as the rows of a
matrix, the columns within each block are pairwise orthogonal. Orthogonality forces all but `T` columns of each block
into a space of half the dimension.

Lemma 9.2 is proved for correlations and not for biases. The bound `2^(-d/4)` then holds for a set of any size, and
gives the paper's bias of `2^(-d/20)` on a set of `2^(0.8d)` points. So small pieces need not be discarded later.
-/

noncomputable section

namespace DepthThree

open Finset Module Submodule

/-! ## Random vectors are rarely orthogonal -/

section Orthogonal

variable {κ : Type} [Fintype κ] [DecidableEq κ] {B T : ℕ}

/-- A random vector is unlikely to lie both in a space and in its orthogonal complement. -/
theorem pr_mem_inf_perp (D : Submodule 𝔽₂ (Fin T → 𝔽₂)) :
    (unif (Fin T → 𝔽₂)).pr (· ∈ D ⊓ D.perp) ≤ (2 : ℝ) ^ (-(T / 2) : ℝ) := by
  have half := finrank_add_finrank_le_of_le_perp (S := D ⊓ D.perp) (T := D ⊓ D.perp)
    (inf_le_right.trans (perp_anti inf_le_left))
  rw [pr_unif', Module.natCard_eq_pow_finrank (K := 𝔽₂) (V := (D ⊓ D.perp : Submodule 𝔽₂ _))]
  generalize finrank 𝔽₂ (D ⊓ D.perp : Submodule 𝔽₂ _) = n at half
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat] at half ⊢
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_sub two_pos]
  rify at half
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)

/-- The span of the vectors of one block whose indices are in `J`. -/
def blockSpan (block : κ → Fin B) (v : κ → Fin T → 𝔽₂) (J : Finset κ) (h : Fin B) : Submodule 𝔽₂ (Fin T → 𝔽₂) :=
  span 𝔽₂ (v '' {i | i ∈ J ∧ block i = h})

/-- Choose a basis in each block. -/
theorem exists_bases (block : κ → Fin B) (v : κ → Fin T → 𝔽₂) :
    ∃ J : Finset κ, #J ≤ B * T ∧ ∀ l, v l ∈ blockSpan block v J (block l) := by
  choose t _ _ spans card using fun h =>
    exists_finset_extension_span_eq (K := 𝔽₂) (fun i : {i // block i = h} => v i) (s := ∅) linearIndependent_empty_type
  refine ⟨univ.biUnion fun h => (t h).image Subtype.val, ?_, fun l => ?_⟩
  · refine (card_biUnion_le_card_mul _ _ T fun h _ => ?_).trans (by simp)
    grw [card_image_le, card h, Submodule.finrank_le, finrank_fin_fun]
  · refine span_mono ?_ ((spans (block l)).ge (subset_span ⟨⟨l, rfl⟩, rfl⟩))
    rintro _ ⟨i, rfl⟩
    exact ⟨i.1.1, ⟨mem_biUnion.2 ⟨block l, mem_univ _, mem_image_of_mem _ i.2⟩, i.1.2⟩, rfl⟩

/-- **Lemma 9.1,** for all blocks at once. -/
theorem pr_orthogonal_le (block : κ → Fin B) :
    ((unif (κ → Fin T → 𝔽₂)).pr fun v => ∀ i l, i ≠ l → block i = block l → v i ⬝ᵥ v l = 0) ≤
      (2 : ℝ) ^ (Fintype.card κ - T / 2 * (Fintype.card κ - B * T) : ℝ) := by
  let room (J : Finset κ) (v : κ → Fin T → 𝔽₂) (l : κ) :=
    blockSpan block v J (block l) ⊓ (blockSpan block v J (block l)).perp
  have forced (J : Finset κ) (hJ : J ∈ ({J | #J ≤ B * T} : Finset (Finset κ))) :
      ((unif (κ → Fin T → 𝔽₂)).pr fun v => ∀ l ∈ Jᶜ, v l ∈ room J v l) ≤
        (2 : ℝ) ^ (-(T / 2 * (Fintype.card κ - B * T)) : ℝ) := by
    -- Draw the vectors outside `J` again.
    rw [unif_fun, Law.iid, ← Law.pi_resample _ (· ∈ Jᶜ), Law.pr_bind]
    refine Law.ex_le_const _ fun v => ?_
    have same (w : κ → Fin T → 𝔽₂) : blockSpan block (fun i => if i ∈ Jᶜ then w i else v i) J = blockSpan block v J :=
      funext fun h => by
        rw [blockSpan, blockSpan, Set.image_congr (g := v) fun i hi => ite_eq_right (by simpa using hi.1)]
    calc _ = ∏ l ∈ Jᶜ, (unif (Fin T → 𝔽₂)).pr (· ∈ room J v l) := by
          rw [Law.pr_map, ← Law.pr_pi_forall_mem]
          exact Law.pr_congr _ fun w => forall₂_congr fun l hl => by simp only [room, same, ite_eq_left hl]
      _ ≤ ∏ _l ∈ Jᶜ, (2 : ℝ) ^ (-(T / 2) : ℝ) :=
        prod_le_prod₀ (fun _ _ => Law.pr_nonneg _ _) fun l _ => pr_mem_inf_perp _
      _ ≤ _ := by
          have : (#J : ℝ) ≤ B * T := by exact_mod_cast (mem_filter.1 hJ).2
          rw [prod_const, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, card_compl, Nat.cast_sub (card_le_univ J)]
          exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [mul_le_mul_of_nonneg_left this T.cast_nonneg])
  refine le_trans (Law.pr_mono _ fun v orthogonal => ?_) ((Law.pr_exists_mem_le_card_mul _ _ forced).trans ?_)
  · obtain ⟨J, small, spans⟩ := exists_bases block v
    refine ⟨J, mem_filter.2 ⟨mem_univ J, small⟩, fun l hl => ⟨spans l, mem_perp_span.2 ?_⟩⟩
    rintro _ ⟨i, ⟨hi, eq⟩, rfl⟩
    exact orthogonal i l (fun h => mem_compl.1 hl (h ▸ hi)) eq
  · rw [sub_eq_add_neg _ (T / 2 * _ : ℝ), Real.rpow_add two_pos, Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_univ _).trans Fintype.card_finset.le)
      (Real.rpow_nonneg zero_le_two _)

end Orthogonal

/-! ## The moment -/

/-- For a random linear function `a` of the features `φ z`, the `T`-th moment of the correlation with any set is at most
the probability that the features of `T` random points add up to zero. -/
theorem moment_le {κ E : Type} [Fintype κ] [Fintype E] (φ : (κ → Bool) → E → 𝔽₂) (W : (κ → Bool) → Prop) {T : ℕ}
    (even : Even T) : ((unif (E → 𝔽₂)).ex fun a => correlation (fun z => bitSign (φ z ⬝ᵥ a)) W ^ T) ≤
      (unif (Fin T → κ → Bool)).pr fun z => ∑ t, φ (z t) = 0 := by
  classical
  have expand (a : E → 𝔽₂) : correlation (fun z => bitSign (φ z ⬝ᵥ a)) W ^ T =
      (unif (Fin T → κ → Bool)).ex fun z => if ∀ t, W (z t) then bitSign ((∑ t, φ (z t)) ⬝ᵥ a) else 0 := by
    have := ex_unif_prod (ι := Fin T) fun _ (z : κ → Bool) => if W z then bitSign (φ z ⬝ᵥ a) else 0
    rw [prod_const, card_univ, Fintype.card_fin] at this
    rw [correlation_eq, even.pow_abs, ← this]
    exact Law.ex_congr _ fun z => by simp [prod_ite_zero, sum_dotProduct, bitSign_sum]
  rw [Law.ex_congr _ expand, Law.ex_comm, Law.pr_eq]
  refine Law.ex_mono _ fun z => ?_
  by_cases h : ∀ t, W (z t)
  · simp only [ite_eq_left h, Cube.ex_bitSign_dotProduct, le_rfl]
  · simp only [ite_eq_right h, Law.ex_const]
    split_ifs <;> norm_num

variable {r : ℕ}

/-- The subcube of `𝔽₂^r` through `c` with the free coordinates `I`. -/
def subcubePoint (I : Finset (Fin r)) (c : Fin r → 𝔽₂) (z : I → Bool) (i : Fin r) : 𝔽₂ :=
  c i + if h : i ∈ I then cubePoint z ⟨i, h⟩ else 0

/-- **Lemma 9.2.** A random form with `B` blocks is very unlikely to be correlated with a given subset of a subcube of
dimension `d`. -/
theorem pr_form_correlated_le {d B T : ℕ} (blocks : r ≤ B * blockSize r) (even : Even T) (large : 200 ≤ T)
    (small : 100 * (B * T) ≤ d) {I : Finset (Fin r)} (hd : #I = d) (c : Fin r → 𝔽₂) (W : (I → Bool) → Prop) :
    ((unif (Pair r → 𝔽₂)).pr fun a =>
      (2 : ℝ) ^ (-0.25 * d : ℝ) < correlation (fun z => bitSign (form a (subcubePoint I c z))) W) ≤
      (2 : ℝ) ^ (-0.24 * d * T : ℝ) := by
  let φ (z : I → Bool) (e : Pair r) := subcubePoint I c z e.1.1 * subcubePoint I c z e.1.2
  let block (i : I) : Fin B := ⟨i.1 / blockSize r, Nat.div_lt_of_lt_mul (i.1.2.trans_le (by rwa [mul_comm]))⟩
  let columns (z : Fin T → I → Bool) (i : I) (t : Fin T) := subcubePoint I c (z t) i
  have linear (a z) : form a (subcubePoint I c z) = φ z ⬝ᵥ a := sum_congr rfl fun e _ => by dsimp only [φ]; ring
  have uniform : law columns = unif _ := law_bijective <| Function.bijective_iff_has_inverse.2
    ⟨fun v t i => decide (v i t ≠ c i), fun z => by
      funext t i
      cases h : z t i <;> simp [columns, subcubePoint, cubePoint, h], fun v => by
      funext i t
      simp only [columns, subcubePoint, cubePoint, dite_eq_left i.2, Subtype.coe_eta]
      exact (by decide : ∀ a b : 𝔽₂, (a + if decide (b ≠ a) = true then 1 else 0) = b) _ _⟩
  have moment : ((unif (Pair r → 𝔽₂)).ex fun a => correlation (fun z => bitSign (φ z ⬝ᵥ a)) W ^ T) ≤
      (2 : ℝ) ^ (d - T / 2 * (d - B * T) : ℝ) := by
    have := pr_orthogonal_le (T := T) block
    rw [← pr_unif_comp uniform, Fintype.card_coe, hd] at this
    refine (moment_le φ W even).trans (le_trans (Law.pr_mono _ fun z zero i l ne same => ?_) this)
    have pair (i l : I) (lt : i.1 < l.1) (same : block i = block l) : columns z i ⬝ᵥ columns z l = 0 :=
      (Finset.sum_apply (⟨(i, l), lt, congrArg Fin.val same⟩ : Pair r) univ fun t => φ (z t)).symm.trans
        (congrFun zero _)
    rcases lt_or_gt_of_ne (Subtype.coe_injective.ne ne) with lt | gt
    exacts [pair i l lt same, (dotProduct_comm _ _).trans (pair l i gt same.symm)]
  have pos : (0 : ℝ) < 2 ^ (-0.25 * d : ℝ) := by positivity
  simp only [linear]
  calc _ ≤ (unif (Pair r → 𝔽₂)).pr fun a =>
          ((2 : ℝ) ^ (-0.25 * d : ℝ)) ^ T ≤ correlation (fun z => bitSign (φ z ⬝ᵥ a)) W ^ T :=
        Law.pr_mono _ fun a h => pow_le_pow_left₀ pos.le h.le T
    _ ≤ (2 : ℝ) ^ (d - T / 2 * (d - B * T) : ℝ) / ((2 : ℝ) ^ (-0.25 * d : ℝ)) ^ T :=
        (Law.pr_ge_le _ (fun _ => even.pow_nonneg _) (pow_pos pos T)).trans
          (div_le_div_of_nonneg_right moment (pow_pos pos T).le)
    _ ≤ _ := by
        rify at large small
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_sub two_pos]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two (by
          linarith [mul_le_mul_of_nonneg_left large d.cast_nonneg, mul_le_mul_of_nonneg_left small T.cast_nonneg])

end DepthThree
