import Shared.LinearAlgebra.Binomial
import Shared.LinearAlgebra.GrowthTactic
import LongSecrets.Statements
import LongSecrets.AlmostAll
import LongSecrets.Korshunov.Correlation
import LongSecrets.Linear.Equivalence
/-!
# Multilinear schemes need an exponentially long secret (Section 3)

There are too few small matrices to go round. A multilinear scheme is linear over the prime field, and one nonzero secret is enough
to tell which sets are authorized. So a scheme whose shares have `B` bits gives a description of its access structure in about
`(n B)²` bits, whereas a typical access structure needs `C(n, n/2)`.
-/
noncomputable section
namespace LongSecrets
open Finset Filter Module
variable {n : ℕ}

open Classical in
/-- The access structure of a span program. Here `v` lists the shares of a nonzero secret, and the `M k` span the sharings of zero. A
set is authorized if no sharing of zero cancels its part of `v`. -/
def described {p d : ℕ} (v : Fin n → Fin d → ZMod p) (M : Fin (n * d) → Fin n → Fin d → ZMod p) : Family n :=
  univ.filter fun A : Finset (Fin n) => ¬∃ w ∈ Submodule.span (ZMod p) (Set.range M), ∀ i ∈ A, v i + w i = 0

/-- The access structures of the span programs, modulo any `p ≤ 2 ^ B`, in which a share has at most `B` bits. -/
def describable (n B : ℕ) : Finset (Family n) :=
  (range (2 ^ B)).biUnion fun q => univ.image (described (n := n) (p := q + 1) (d := Nat.log (q + 1) (2 ^ B))).uncurry

theorem card_describable_le (n B : ℕ) : #(describable n B) ≤ 2 ^ (B + B * n * (n * B + 1)) := by
  rw [pow_add]
  refine (card_biUnion_le_card_mul _ _ _ fun q _ => card_image_le.trans ?_).trans_eq (by rw [card_range])
  have fits := Nat.pow_log_le_self (q + 1) (Nat.two_pow_pos B).ne'
  have short : Nat.log (q + 1) (2 ^ B) ≤ B := by
    rcases q with _ | q
    · simp
    · exact (Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.pow_le_pow_left (by omega) _).trans fits)
  simp only [card_univ, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [← pow_succ', pow_mul 2, pow_mul 2]
  exact (Nat.pow_le_pow_left (Nat.pow_le_pow_left fits n) _).trans (Nat.pow_le_pow_right (by positivity) (by gcongr))

/-- A subspace is spanned by as many vectors as the dimension of the whole space. -/
theorem exists_span_eq {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Finite V] (W : Submodule K V) {m : ℕ}
    (h : finrank K V ≤ m) : ∃ M : Fin m → V, Submodule.span K (Set.range M) = W := by
  let b := finBasis K W
  refine ⟨fun k => if hk : k < finrank K W then b ⟨k, hk⟩ else 0, le_antisymm (Submodule.span_le.2 ?_) fun w hw => ?_⟩
  · rintro _ ⟨k, rfl⟩
    beta_reduce
    split_ifs <;> simp
  · rw [show w = W.subtype ⟨w, hw⟩ from rfl, ← b.sum_repr ⟨w, hw⟩, map_sum]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k.castLE (W.finrank_le.trans h), by simp⟩)

/-- A scheme with short shares gives a small span program. -/
theorem LinearScheme.Realizes.mem_describable {F : Type} [Field F] [Finite F] {L B : ℕ} {σ : LinearScheme F L (Fin n)}
    {Γ : AccessStructure n} (h : σ.Realizes Γ) (hL : L ≠ 0) (short : ∀ i, Nat.card (σ.Share i) ≤ 2 ^ B) :
    Γ.authorized ∈ describable n B := by
  have authorized_iff (A) : A ∈ Γ.authorized ↔ ¬∃ r, ∀ i ∈ A, σ.share i (1, r) = 0 :=
    ⟨fun hA ⟨r, zero⟩ => one_ne_zero (α := F) (congrFun (h.1 A hA 1 r zero) ⟨0, Nat.pos_of_ne_zero hL⟩),
      not_imp_comm.1 fun hA => h.2 A hA 1⟩
  -- Pass to the prime field, over which a share has at most `d` coordinates.
  obtain ⟨p, _⟩ := CharP.exists F
  have prime : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let scalar := ZMod.castHom (dvd_refl p) F
  let _ := Module.compHom σ.Coins scalar
  let _ := fun i => Module.compHom (σ.Share i) scalar
  have dimension (i) : finrank (ZMod p) (σ.Share i) ≤ Nat.log p (2 ^ B) :=
    Nat.le_log_of_pow_le prime.out.one_lt (by simpa [natCard_eq_pow_finrank (K := ZMod p) (V := σ.Share i)] using short i)
  obtain ⟨v, M, hΓ⟩ : ∃ v M, described (p := p) (d := Nat.log p (2 ^ B)) v M = Γ.authorized := by
    let e (i) := pad (ZMod p) (σ.Share i) (Fin (Nat.log p (2 ^ B)) → ZMod p)
    let ofZero (i) : σ.Coins →ₗ[ZMod p] σ.Share i :=
      ⟨(σ.share i ∘ₗ .inr F _ _).toAddHom, fun c => (σ.share i ∘ₗ .inr F _ _).map_smul (scalar c)⟩
    obtain ⟨M, hM⟩ := exists_span_eq (LinearMap.range (.pi fun i => e i ∘ₗ ofZero i)) (m := n * Nat.log p (2 ^ B))
      (by simp [finrank_pi_fintype])
    have cancels (i r) : e i (σ.share i (1, 0)) + e i (ofZero i r) = 0 ↔ σ.share i (1, r) = 0 := by
      rw [← map_add, (e i).map_eq_zero_iff (pad_injective (by simpa using dimension i)),
        show ofZero i r = σ.share i (0, r) from rfl, ← map_add]
      simp
    refine ⟨fun i => e i (σ.share i (1, 0)), M, Finset.ext fun A => ?_⟩
    simp only [described, mem_filter, hM]
    simp [authorized_iff, cancels]
  rcases le_or_gt p (2 ^ B) with small | large
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' prime.out.one_le
    exact mem_biUnion.2 ⟨q, mem_range.2 small, mem_image.2 ⟨(v, M), mem_univ _, hΓ⟩⟩
  · -- If even one field element is too long, then the shares are empty and no set is authorized.
    have : IsEmpty (Fin (Nat.log p (2 ^ B))) := by rw [Nat.log_of_lt large]; infer_instance
    refine mem_biUnion.2 ⟨0, mem_range.2 (Nat.two_pow_pos B), mem_image.2 ⟨0, mem_univ _, hΓ ▸ Finset.ext fun A => ?_⟩⟩
    simp only [Function.uncurry, described, mem_filter, mem_univ, true_and]
    exact not_congr (iff_of_true ⟨0, Submodule.zero_mem _, by simp⟩ ⟨0, Submodule.zero_mem _, fun _ _ => Subsingleton.elim _ _⟩)

/-- With shares of `2 ^ (α n)` bits for `α < 1/2`, there are too few descriptions. -/
theorem almostAll_not_describable {α : ℝ} (pos : 0 < α) (lt_half : α < 1 / 2) :
    AlmostAll fun n Γ => Γ.authorized ∉ describable n ⌈(2 : ℝ) ^ (α * n)⌉₊ := by
  refine .of_few_exceptions (δ := fun n => (2 ^ n)⁻¹) (by growth) ?_
  have small : ∀ᶠ n : ℕ in atTop, letI B := ⌈(2 : ℝ) ^ (α * n)⌉₊;
      (n + (B + B * n * (n * B + 1)) : ℕ) ≤ 2 ^ n / √(2 * (n + 1)) := by growth
  filter_upwards [small] with n small
  refine ⟨_, ?_, fun _ => id⟩
  rw [le_inv_mul_iff₀ (by positivity)]
  norm_cast
  calc _ ≤ 2 ^ n * 2 ^ _ := Nat.mul_le_mul_left _ (card_describable_le n _)
    _ ≤ 2 ^ n.choose (n / 2) := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right two_pos (Nat.cast_le.1 (small.trans (Nat.two_pow_div_sqrt_le_choose_half n)))
    _ ≤ #(upSets n) := (two_pow_le_card_containing n _).trans (card_filter_le _ _)

/-- **The shares must be long,** since a scheme with short shares gives a short description. -/
theorem shares_must_be_long : SharesMustBeLong := by
  intro ε pos
  obtain ⟨α, hα, lt_half⟩ := _root_.exists_between (show max 0 (1 / 2 - ε) < 1 / 2 from max_lt (by norm_num) (by linarith))
  rw [max_lt_iff] at hα
  refine (almostAll_not_describable hα.1 lt_half).mono <| .of_forall fun n Γ hΓ F _ _ L σ linear realizes => ?_
  obtain ⟨σ, hL, rfl⟩ := linear.exists_eq
  by_contra! short
  refine hΓ (((σ.realizes_iff hL Γ).1 realizes).mem_describable hL fun i => ?_)
  have : bits (σ.Share i) ≤ ⌈(2 : ℝ) ^ (α * n)⌉₊ := (short i).le.trans <|
    (Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_right hα.2.le n.cast_nonneg)).trans (Nat.le_ceil _)
  rw [bits, Real.logb_le_iff_le_rpow one_lt_two (Nat.cast_pos.2 Nat.card_pos), Real.rpow_natCast] at this
  exact_mod_cast this

/-- **The secret must be long,** if it is within a polynomial factor of the shares. -/
theorem secret_must_be_long : SecretMustBeLong := by
  intro ε pos d
  have large : ∀ᶠ n : ℕ in atTop, n ^ d * (2 : ℝ) ^ ((1 / 2 - ε) * n) ≤ 2 ^ ((1 / 2 - ε / 2) * n) := by growth
  refine (shares_must_be_long (ε / 2) (by positivity)).mono ?_
  filter_upwards [large, eventually_gt_atTop 0] with n large hn Γ long F _ _ L ⟨σ, linear, realizes, ratio⟩
  obtain ⟨i, long⟩ := long F L σ linear realizes
  exact le_of_mul_le_mul_left (large.trans (long.trans (σ.bits_le ratio i))) (by positivity)

end LongSecrets
