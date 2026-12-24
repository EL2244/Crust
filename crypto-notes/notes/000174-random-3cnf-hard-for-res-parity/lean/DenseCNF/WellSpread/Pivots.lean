import DenseCNF.Matroids.SwapRounding
import DenseCNF.WellSpread.Paths
/-!
# Random exchanges leave a fraction of every space unanswered (Section 10.3)

Swap rounding picks a set `D` of clauses with independent sinks, and each of them tosses a coin to decide whether its
path shifts, which brings its sink into use in place of its own form. A space `Z` of dimension `d` has at most `d`
pivots among the owned forms and these sinks. Each pivot is left unused with probability `Ω(a)`, and each unused pivot
is a dimension of `Z` that the used forms do not span.
-/
noncomputable section
namespace DenseCNF.WellSpread.Exchanges
open Finset
variable {G α ι : Type} [AddCommGroup G] [Module 𝔽₂ G] [Finite G] [DecidableEq ι] [Fintype ι]
  {clause : α → ι} {form : α → G} {a : ℝ} (X : Exchanges clause form a) {Z : Space G} {D I J : Finset ι}

/-- The span of the forms that the clauses use when the paths from `D` shift. -/
def used (D : Finset ι) : Space G := spanOf X.own Dᶜ ⊔ spanOf X.sink D

/-- The owned forms of `I` and the sinks of `J` are independent modulo `Z`. The remaining ones are the pivots of `Z`. -/
structure NonPivots (Z : Space G) (I J : Finset ι) : Prop where
  own : IndependentOver Z X.own I
  sink : IndependentOver (Z ⊔ spanOf X.own univ) X.sink J

variable {X}

/-- Each used form that is not a pivot adds a dimension to `Z`. -/
theorem NonPivots.le_dim (h : X.NonPivots Z I J) (D : Finset ι) :
    dim Z + #{i | if i ∈ D then i ∈ J else i ∈ I} ≤ dim (Z ⊔ X.used D) := by
  have kept := (h.own.mono le_rfl (sdiff_subset (t := D))).dim_sup
  have taken := (h.sink.mono (X := Z ⊔ spanOf X.own (I \ D)) (by gcongr; simp) (inter_subset_left (s₂ := D))).dim_sup
  have count : #{i | if i ∈ D then i ∈ J else i ∈ I} ≤ #(I \ D) + #(J ∩ D) :=
    (card_le_card (by grind)).trans (card_union_le _ _)
  have : dim (Z ⊔ spanOf X.own (I \ D) ⊔ spanOf X.sink (J ∩ D)) ≤ dim (Z ⊔ X.used D) := by
    rw [used, sup_assoc]; gcongr <;> intro i <;> simp
  omega

/-- If the sinks are independent of each other and of the owned forms, then so are the forms that are used. -/
theorem card_le_dim_used (h : IndependentOver (spanOf X.own univ) X.sink D) : Fintype.card ι ≤ dim (X.used D) := by
  have := NonPivots.le_dim (X := X) (Z := ⊥) ⟨X.independent, h.mono (by simp) subset_rfl⟩ D
  rwa [filter_true_of_mem (by simp), dim_bot, zero_add, bot_sup_eq] at this

/-- The mean over the coins, for a fixed `D`. Each dimension of `Z` contributes a factor of at most `3 / 4`, except for
the owned pivots, `Iᶜ`, that lie outside `D`: these are always used. -/
theorem ex_coins_le (hI : IndependentOver Z X.own I) (spans : Z ⊔ spanOf X.own I = Z ⊔ spanOf X.own univ)
    (hD : IndependentOver (spanOf X.own univ) X.sink D) :
    (((coin (1 / 2)).iid ι).ex fun c => 2 ^ Fintype.card ι / 2 ^ dim (Z ⊔ X.used {i ∈ D | c i})) ≤
      (3 / 4) ^ (dim Z - #Iᶜ) * ∏ i ∈ D, (1 - if i ∈ Iᶜ then 1 / 4 else 0) := by
  obtain ⟨J, sub, hJ, spans'⟩ := exists_basis_over (Z ⊔ spanOf X.own univ) X.sink D
  obtain ⟨rest, pivots⟩ : ∃ rest, dim Z = #Iᶜ + #(D \ J) + rest := Nat.exists_eq_add_of_le <| by
    have := dim_mono (sup_le_sup_right (le_sup_right : _ ≤ Z ⊔ spanOf X.own univ) (spanOf X.sink D))
    rw [← spans', hJ.dim_sup, ← spans, hI.dim_sup, hD.dim_sup] at this
    have owned : Fintype.card ι ≤ dim (spanOf X.own univ) := by simpa [independentOver_iff] using X.independent
    have := card_add_card_compl I
    have := card_sdiff_add_card_eq_card sub
    omega
  -- A clause costs a factor 2 if the form that it uses is a pivot.
  let cost (i : ι) (b : Bool) : ℝ := if (if i ∈ D ∧ b then i ∈ J else i ∈ I) then 1 else 2
  have pointwise (c : ι → Bool) :
      (2 : ℝ) ^ Fintype.card ι / 2 ^ dim (Z ⊔ X.used {i ∈ D | c i}) ≤ (∏ i, cost i (c i)) / 2 ^ dim Z := by
    have := NonPivots.le_dim ⟨hI, hJ⟩ {i ∈ D | c i}
    have := card_filter_add_card_filter_not (s := univ) fun i => if i ∈ D ∧ c i then i ∈ J else i ∈ I
    simp only [mem_filter, card_univ] at *
    rw [prod_ite, prod_const_one, one_mul, prod_const, div_le_div_iff₀ (by positivity) (by positivity), ← pow_add,
      ← pow_add]
    exact pow_le_pow_right₀ one_le_two (by omega)
  have mean (i : ι) : (coin (1 / 2)).ex (cost i) ≤ (if i ∈ Iᶜ then 2 else 1) * (if i ∈ D \ J then 3 / 2 else 1) *
      if i ∈ D then 1 - if i ∈ Iᶜ then 1 / 4 else 0 else 1 := by
    rw [ex_coin (by norm_num) (by norm_num)]
    by_cases hD : i ∈ D <;> by_cases hI : i ∈ I <;> by_cases hJ : i ∈ J <;> norm_num [cost, hD, hI, hJ]
  have product := prod_le_prod₀ (s := univ)
    (fun i _ => Law.ex_nonneg _ (cost i) fun b => by simp only [cost]; split_ifs <;> norm_num) fun i _ => mean i
  simp only [prod_mul_distrib, prod_ite_mem, univ_inter, prod_const] at product
  refine (Law.ex_mono _ pointwise).trans ?_
  rw [Law.ex_div_const, Law.ex_pi_prod, div_le_iff₀' (by positivity), ← mul_assoc]
  refine product.trans (mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun i _ => by split_ifs <;> norm_num))
  rw [pivots, add_assoc, Nat.add_sub_cancel_left, pow_add 2, mul_assoc, ← mul_pow,
    show (2 * (3 / 4) : ℝ) = 3 / 2 by norm_num]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by simp)) (by simp)

/-- **A random choice of independent forms,** one for each clause, that is likely to leave a fraction `Ω(a)` of the
dimension of any given space outside its span. -/
theorem exists_random_transversal (X : Exchanges clause form a) (ha : 0 < a) (ha1 : a ≤ 1) : ∃ ν : Law (ι → α),
    (∀ t ∈ ν.support, (∀ i, clause (t i) = i) ∧ Fintype.card ι ≤ dim (spanOf (form ∘ t) univ)) ∧
    ∀ Z, (ν.ex fun t => 2 ^ Fintype.card ι / 2 ^ dim (Z ⊔ spanOf (form ∘ t) univ)) ≤ (1 - a / 12) ^ dim Z := by
  have feasible : Polytope.Feasible (fun D => dimOver (spanOf X.sink D) (spanOf X.own univ)) fun _ => a / 3 :=
    ⟨fun _ => by positivity, fun D => by rw [sum_const, nsmul_eq_mul]; linarith [X.sinks_spread D]⟩
  obtain ⟨ν, independent, negative⟩ := feasible.round (isRank_dimOver _ _)
    fun i => (dimOver_le_dim _ _).trans (dim_spanOf_le _ {i})
  simp only [← independentOver_iff] at independent
  choose t transversal uses using X.exchange
  refine ⟨ν.bind fun D => ((coin (1 / 2)).iid ι).map fun c => t {i ∈ D | c i}, ?_, fun Z => ?_⟩
  · simp only [Law.mem_support_bind, Law.mem_support_map]
    rintro _ ⟨D, hD, c, -, rfl⟩
    exact ⟨transversal _, (card_le_dim_used (.mono (independent D hD) le_rfl (filter_subset _ D))).trans
      (dim_mono (uses _))⟩
  obtain ⟨I, -, hI, spans⟩ := exists_basis_over Z X.own univ
  have few : #Iᶜ ≤ dim Z := by
    have := dim_mono (sup_le_sup_right (bot_le : ⊥ ≤ Z) (spanOf X.own univ))
    rw [← spans, hI.dim_sup, X.independent.dim_sup, card_univ, ← card_add_card_compl I] at this
    omega
  calc _ ≤ ν.ex fun D => (3 / 4) ^ (dim Z - #Iᶜ) * ∏ i ∈ D, (1 - if i ∈ Iᶜ then 1 / 4 else 0) :=
        ν.ex_mono_support fun D hD => (ex_coins_le hI spans (independent D hD)).trans' <| Law.ex_mono _ fun c =>
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_right₀ one_le_two (dim_mono (sup_le_sup_left (uses _) Z)))
    _ ≤ (3 / 4) ^ (dim Z - #Iᶜ) * (1 - a / 12) ^ #Iᶜ := by
      rw [Law.ex_const_mul]
      refine mul_le_mul_of_nonneg_left ((negative _ fun i => by split_ifs <;> norm_num).trans_eq ?_) (by positivity)
      rw [← prod_const, ← univ_inter Iᶜ, ← prod_ite_mem, univ_inter]
      exact prod_congr rfl fun i _ => by split_ifs <;> ring
    _ ≤ (1 - a / 12) ^ (dim Z - #Iᶜ) * (1 - a / 12) ^ #Iᶜ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by linarith) _) (pow_nonneg (by linarith) _)
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel few]

end DenseCNF.WellSpread.Exchanges
