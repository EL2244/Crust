import LinearLength.Background.Determined
import LinearLength.Background.Field
import LinearLength.Background.Hypergraph
import LinearLength.Statements.Sections
import Shared.Algebra.Codes.Dual
import Shared.LinearAlgebra.Logb

/-!
# The rank test (Lemma 3.2)

One word becomes many: it is split into bits, and each bit is multiplied by every multiplier. If the word adds up the
unknowns of each edge, then all these products lie in one small code, apart from their errors, which share their
positions. If the word is uniform, then there are so many products that they span almost everything.
-/

noncomputable section

namespace LinearLength
open Complexity Finset Hypergraph LinearCode Real

variable {E F K : Type} [Field F] [Bits K] {k : ℕ} {H : Hypergraph k} {γ σ τ : ℝ}

section
variable {T : LinearCode F E} {S C : Finset E} {z z' : E → K}

theorem mul_bit_mem_products {β : E → F} (multiplier : β ∈ T) (z : E → K) (t : Idx K) :
    (fun e => β e * (bit t (z e)).val) ∈ products T z := Submodule.subset_span ⟨β, multiplier, t, rfl⟩

/-- The corank depends only on the values of the word on `C`. -/
theorem corank_congr (agree : ∀ e ∈ C, z e = z' e) : corank T C z = corank T C z' := by
  have le {z z' : E → K} (agree : ∀ e ∈ C, z e = z' e) :
      restricted (products T z) C ≤ restricted (products T z') C := by
    rw [products, restricted_span, Submodule.span_le]
    rintro _ ⟨_, ⟨β, multiplier, t, rfl⟩, rfl⟩
    refine mem_restricted.2 ⟨_, mul_bit_mem_products multiplier z' t, funext fun e => ?_⟩
    by_cases inside : e ∈ C <;> simp [inside, agree]
  rw [corank, corank, le_antisymm (le agree) (le fun e inside => (agree e inside).symm)]

/-- Each further position adds at most one to the dimension of the span, so the corank does not fall. -/
theorem corank_mono [Fintype E] (subset : S ⊆ C) : corank T S z ≤ corank T C z := by
  classical
  have split : restricted (products T z) C ≤ restricted (products T z) S ⊔ restricted (products T z) (C \ S) := by
    refine restricted_le_iff.2 fun w mem =>
      Submodule.mem_sup.2 ⟨_, indicator_mem_restricted mem, _, indicator_mem_restricted mem, funext fun e => ?_⟩
    by_cases inside : e ∈ S
    · simp [inside, subset inside]
    · simp [inside, Set.indicator_apply]
  have span : (restricted (products T z) C).dim ≤ (restricted (products T z) S).dim + #(C \ S) :=
    (Submodule.finrank_mono split).trans <| (Submodule.finrank_add_le_finrank_add_finrank ..).trans <|
      Nat.add_le_add_left (dim_restricted_le_card ..) _
  have positions := card_sdiff_add_card_eq_card subset
  rw [corank, corank]
  omega

end

variable [AddCommGroup K] [LinearBits K]

/-! ## Sums of unknowns have a large corank -/

/-- Addition acts on each bit separately. So if all coefficients are `1`, then in every product each unknown contributes
a multiplier restricted to its own edges. -/
theorem products_of_sums_le [CharP F 2] (T : LinearCode F H.Edge) (x : H.Unknown → K) :
    products T (fun e => ∑ i, x (H.unknown e i)) ≤ ⨆ v, restricted T (H.edgesAt v) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨β, multiplier, t, rfl⟩
  have contributions : (fun e => β e * (bit t (∑ i, x (H.unknown e i))).val) =
      ∑ v, Set.indicator (H.edgesAt v) (((bit t (x v)).val : F) • β) := funext fun e => by
    have cast (b : F2) : (b.val : F) = ZMod.castHom dvd_rfl F b := ZMod.natCast_val b
    rw [Finset.sum_apply, sum_indicator_edgesAt, bit_sum]
    simp only [cast, map_sum, mul_comm (β e), sum_mul, Pi.smul_apply, smul_eq_mul]
  rw [contributions]
  exact Submodule.sum_mem _ fun v _ => Submodule.mem_iSup_of_mem v (indicator_mem_restricted (T.smul_mem _ multiplier))

/-- **Lemma 3.2 (a).** -/
theorem corank_of_sums : CorankOfSums := by
  intro F _ _ n k H T γ σ multipliers C z x S subset sums
  let span := restricted (products T fun e => ∑ i, x (H.unknown e i)) S
  have small : span.dim ≤ ∑ v, (restricted T (H.edgesAt v)).dim :=
    (dim_restricted_le_dim ..).trans <| (Submodule.finrank_mono (products_of_sums_le T x)).trans <|
      Submodule.finrank_iSup_le _
  have large : #S - span.dim ≤ corank T C z := (corank_congr sums).ge.trans (corank_mono subset)
  have count : (#S : ℝ) ≤ corank T C z + ∑ v, ((restricted T (H.edgesAt v)).dim : ℝ) := by
    norm_cast
    omega
  linarith [multipliers.small]

/-! ## A uniform word has a small corank -/

/-- The vector `w` is orthogonal to the product of any multiplier and any bit of `z`. -/
def IsCheck [Fintype E] (T : LinearCode F E) (w : E → F) (z : E → K) : Prop :=
  ∀ t, (fun e => ((bit t (z e)).val : F)) ∈ dual (T.map (LinearMap.mulLeft F w))

omit [AddCommGroup K] [LinearBits K] in
/-- The corank is the dimension of a space of checks, so some check has at least that many nonzero coordinates. -/
theorem exists_heavy_check [Fintype E] [DecidableEq F] (T : LinearCode F E) (C : Finset E) (z : E → K) :
    ∃ w, corank T C z ≤ #{e | w e ≠ 0} ∧ IsCheck T w z := by
  classical
  let span := restricted (products T z) C
  obtain ⟨w, ⟨orthogonal, vanishes⟩, heavy⟩ := exists_heavy_word (span.dual.vanishingOn (Cᶜ : Finset E))
  refine ⟨w, le_trans ?_ heavy, ?_⟩
  · have := span.dim_add_dim_dual
    have := dim_restricted_add_dim_vanishingOn span.dual Cᶜ
    have := dim_restricted_le_card span.dual Cᶜ
    have := card_add_card_compl C
    show #C - span.dim ≤ _
    omega
  · rintro t _ ⟨β, multiplier, rfl⟩
    refine (sum_congr rfl fun e _ => ?_).trans
      (orthogonal _ (indicator_mem_restricted (mul_bit_mem_products multiplier z t)))
    by_cases inside : e ∈ C
    · simp only [Set.indicator_of_mem (mem_coe.2 inside), LinearMap.mulLeft_apply, Pi.mul_apply]
      ring
    · simp [vanishes e (mem_compl.2 inside)]

/-- Multiplying a code by `w` leaves it the dimension that it has on the support of `w`. -/
theorem dim_map_mulLeft [Fintype E] [DecidableEq F] (T : LinearCode F E) (w : E → F) :
    dim (T.map (LinearMap.mulLeft F w)) = (restricted T {e | w e ≠ 0}).dim := by
  have kernel : T ⊓ LinearMap.ker (LinearMap.mulLeft F w) = T.vanishingOn ({e | w e ≠ 0} : Finset E) := by
    ext β
    simp [mem_vanishingOn, funext_iff, or_iff_not_imp_left]
  have nullity := Submodule.finrank_map_add_finrank_inf_ker (LinearMap.mulLeft F w) T
  rw [kernel] at nullity
  exact Nat.add_right_cancel (nullity.trans (dim_restricted_add_dim_vanishingOn ..).symm)

theorem cast_bit_injective : Function.Injective fun b : F2 => (b.val : F) := fun a b => by
  obtain rfl | rfl := F2.eq_zero_or_one a <;> obtain rfl | rfl := F2.eq_zero_or_one b <;> simp [ZMod.val_one]

/-- A fixed check determines `d` coordinates of each bit of the word from the others, if the multipliers have dimension
`d` on its support. The bits are independent. -/
theorem pr_isCheck_le [Fintype E] [DecidableEq F] [Finite K] (T : LinearCode F E) (w : E → F) {d : ℝ}
    (large : d ≤ (restricted T {e | w e ≠ 0}).dim) : (unif (E → K)).pr (IsCheck T w) ≤ 2 ^ (-d * len K) := by
  let W := dual (T.map (LinearMap.mulLeft F w))
  have one_bit : (unif (E → F2)).pr (fun b => (fun e => ((b e).val : F)) ∈ W) ≤ 2 ^ (-d) := by
    have codimension : ((restricted T {e | w e ≠ 0}).dim + W.dim : ℝ) = #(univ : Finset E) := by
      exact_mod_cast dim_map_mulLeft T w ▸ dim_add_dim_dual _
    simpa using pr_mem_le (fun _ (b : F2) => (b.val : F)) univ (fun _ _ => cast_bit_injective) W (d := d) (by linarith)
  let split : (E → K) ≃ (Idx K → E → F2) := (Equiv.piCongrRight fun _ => (bitsEquiv K).toEquiv).trans (.piComm _)
  calc _ = (unif (E → F2)).pr (fun b => (fun e => ((b e).val : F)) ∈ W) ^ len K := by
        rw [← card_idx, ← pr_unif_forall, ← pr_unif_equiv split]
        rfl
    _ ≤ _ := by
        rw [rpow_mul zero_le_two, rpow_natCast]
        exact pow_le_pow_left₀ (Law.pr_nonneg ..) one_bit _

/-- **Lemma 3.2 (b).** Each of the `q ^ M` vectors is a heavy check with probability at most `q ^ (-2 M)`. -/
theorem corank_of_uniform : CorankOfUniform := by
  classical
  intro F _ _ n k H T γ σ multipliers C τ τ_pos enough
  generalize size : Fintype.card F = q at enough
  have one_lt : (1 : ℝ) < q := Nat.one_lt_cast.2 (size ▸ Fintype.one_lt_card)
  have γ_pos : 0 < γ := pos_of_mul_pos_right
    (pos_of_mul_pos_left (by linarith [logb_pos one_lt_two one_lt] : 0 < n * γ * τ) τ_pos.le) n.cast_nonneg
  replace enough : 2 * logb 2 q ≤ len (GF n) * γ * τ := enough.trans (by gcongr; exact GF.le_len)
  have unlikely (w : H.Edge → F) (heavy : τ * H.M ≤ #{e | w e ≠ 0}) :
      (unif (H.Edge → GF n)).pr (IsCheck T w) ≤ 1 / q ^ (H.M * 2) :=
    calc _ ≤ (2 : ℝ) ^ (-(γ * (τ * H.M)) * len (GF n)) :=
          pr_isCheck_le T w ((mul_le_mul_of_nonneg_left heavy γ_pos.le).trans (multipliers.large _))
      _ ≤ 2 ^ (logb 2 q * -(H.M * 2 : ℕ)) := rpow_le_rpow_of_exponent_le one_le_two <| by
          push_cast
          linarith [mul_le_mul_of_nonneg_right enough H.M.cast_nonneg]
      _ = _ := by
          rw [rpow_mul zero_le_two, two_rpow_logb (by linarith), rpow_neg q.cast_nonneg, rpow_natCast, one_div]
  calc _ ≤ (unif (H.Edge → GF n)).pr fun z => ∃ w, τ * H.M ≤ #{e | w e ≠ 0} ∧ IsCheck T w z :=
        Law.pr_mono _ fun z large =>
          let ⟨w, heavy, check⟩ := exists_heavy_check T C z
          ⟨w, large.trans (Nat.cast_le.2 heavy), check⟩
    _ ≤ Fintype.card (H.Edge → F) * (1 / q ^ (H.M * 2)) := pr_exists_and_le _ (by positivity) unlikely
    _ = _ := by
        rw [Fintype.card_fun, size, Nat.cast_pow, pow_mul, ← M]
        field_simp

end LinearLength
