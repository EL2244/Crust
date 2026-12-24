import Shared.Probability.Entropy.Families
import RandomShortening.Predictors
import RandomShortening.Tower.Sizes

/-!
# A linear map is determined by its values at a basis of rows

So the entropy of a random map is at most the dimension times the entropy of its value at a typical row. The paper
reveals the values at random rows, called probes. Here the probes are chosen one by one: the rows at which the value is no
more expensive than on average are too many to fit into a subspace of large codimension.
-/

noncomputable section

namespace RandomShortening

open Finset Module Submodule

variable {F V W Ω γ : Type} [Field F] [AddCommGroup V] [Module F V] [Finite V] [AddCommGroup W] [Module F W]

private theorem codim_sup_singleton {S : Submodule F V} {v : V} (h : v ∉ S) : codim (S ⊔ span F {v}) + 1 = codim S := by
  have := finrank_sup_span_singleton h
  have := finrank_add_codim S
  have := finrank_add_codim (S ⊔ span F {v})
  omega

/-- Maps that agree on `S`, and whose graphs are spanned by pairs from one short list, are few. -/
private theorem card_le_of_graph_spanned {pairs : Finset (V × W)} {c : ℕ} (few : #pairs ≤ 2 ^ c) (n : ℕ)
    {𝒜 : Finset (V →ₗ[F] W)} (spanned : ∀ Z ∈ 𝒜, ∀ S : Submodule F V, S ≠ ⊤ → ∃ v ∉ S, (v, Z v) ∈ pairs)
    {S : Submodule F V} (hS : codim S = n) (agree : ∀ Z ∈ 𝒜, ∀ Z' ∈ 𝒜, S ≤ LinearMap.ker (Z - Z')) :
    #𝒜 ≤ 2 ^ (c * n) := by
  classical
  have dims := finrank_add_codim S
  induction n generalizing 𝒜 S with
  | zero =>
    obtain rfl : S = ⊤ := eq_top_of_finrank_eq (by omega)
    exact card_le_one.2 fun Z hZ Z' hZ' => LinearMap.ext fun v => sub_eq_zero.1 (agree Z hZ Z' hZ' mem_top)
  | succ n ih =>
    have proper : S ≠ ⊤ := by rintro rfl; rw [finrank_top] at dims; omega
    calc #𝒜 ≤ #({w ∈ pairs | w.1 ∉ S}.biUnion fun w => {Z ∈ 𝒜 | Z w.1 = w.2}) := by
          refine card_le_card fun Z hZ => ?_
          obtain ⟨v, new, listed⟩ := spanned Z hZ S proper
          exact mem_biUnion.2 ⟨_, mem_filter.2 ⟨listed, new⟩, mem_filter.2 ⟨hZ, rfl⟩⟩
      _ ≤ #{w ∈ pairs | w.1 ∉ S} * 2 ^ (c * n) := by
          refine card_biUnion_le_card_mul _ _ _ fun w hw => ih (S := S ⊔ span F {w.1})
            (fun Z hZ => spanned Z (mem_filter.1 hZ).1) ?_ (fun Z hZ Z' hZ' => ?_) (finrank_add_codim _)
          · have := codim_sup_singleton (mem_filter.1 hw).2
            omega
          · rw [mem_filter] at hZ hZ'
            exact sup_le (agree Z hZ.1 Z' hZ'.1) (span_le.2 (by simp [hZ.2, hZ'.2]))
      _ ≤ 2 ^ c * 2 ^ (c * n) := Nat.mul_le_mul_right _ ((card_filter_le _ _).trans few)
      _ = _ := by rw [← pow_add, Nat.mul_succ, add_comm]

variable [Finite F] {p : Params F} {ν : Law V}

/-- Outside any subspace of large codimension there is a row that costs hardly more than the average. -/
theorem Flat.exists_cheap_row (flat : Flat F p.β ν) {φ : V → ℝ} (nonneg : ∀ v, 0 ≤ φ v)
    (bounded : ∀ v, φ v ≤ (p.D : ℝ) ^ 6) {S : Submodule F V} (hS : p.g ≤ codim S) : ∃ v ∉ S, φ v ≤ ν.ex φ + p.ξ := by
  classical
  by_contra! dear
  have mean : ν.pr (· ∈ S) * 0 + (1 - ν.pr (· ∈ S)) * (ν.ex φ + p.ξ) ≤ ν.ex φ := by
    rw [← Law.ex_ite]
    exact ν.ex_mono fun v => by split_ifs with h; exacts [nonneg v, (dear v h).le]
  have one : (1 : ℝ) ≤ (p.D : ℝ) ^ 6 := one_le_pow₀ (by linarith [p.D_large_real])
  have tiny : 8 * (ν.ex φ + p.ξ) * p.β ≤ p.ξ :=
    p.mul_le_inv_pow 6 (by linarith [ν.ex_le_const bounded, p.ξ_le]) p.β_pos.le (p.β_le_inv_pow (c := 23) (by norm_num))
  have inside := mul_le_mul_of_nonneg_right (flat.pr_le_of_le_codim hS) (add_nonneg (ν.ex_nonneg φ nonneg) p.ξ_pos.le)
  linarith [p.ξ_pos]

/-- Probes that add `n` dimensions to `S`, or all that are left, can be had at the average cost, except for the last few. -/
theorem Flat.exists_cheap_probes (flat : Flat F p.β ν) {φ : V → ℝ} {c : ℝ} (nonneg : ∀ v, 0 ≤ φ v)
    (bounded : ∀ v, φ v ≤ c) (hc : c ≤ (p.D : ℝ) ^ 6) (S : Submodule F V) (n : ℕ) :
    ∃ probes : Finset V, codim (S ⊔ span F (probes : Set V)) ≤ codim S - n ∧
      ∑ v ∈ probes, φ v ≤ n * (ν.ex φ + p.ξ) + c * p.D := by
  classical
  have c_nonneg : 0 ≤ c := (nonneg 0).trans (bounded 0)
  have price : 0 ≤ ν.ex φ + p.ξ := add_nonneg (ν.ex_nonneg φ nonneg) p.ξ_pos.le
  suffices ∃ probes : Finset V, codim (S ⊔ span F (probes : Set V)) ≤ codim S - n ∧
      ∑ v ∈ probes, φ v ≤ n * (ν.ex φ + p.ξ) + c * (p.g - codim (S ⊔ span F (probes : Set V)) : ℕ) by
    obtain ⟨probes, spans, cost⟩ := this
    exact ⟨probes, spans, cost.trans (by gcongr; have := p.sizes; omega)⟩
  induction n with
  | zero => exact ⟨∅, by simp, by simpa using mul_nonneg c_nonneg (Nat.cast_nonneg _)⟩
  | succ n ih =>
    obtain ⟨probes, spans, cost⟩ := ih
    generalize hS' : S ⊔ span F (probes : Set V) = S' at spans cost
    rw [Nat.cast_succ]
    by_cases done : S' = ⊤
    · exact ⟨probes, by rw [hS', done]; simp [codim], by rw [hS']; linarith⟩
    obtain ⟨v, new, cheap⟩ : ∃ v ∉ S', p.g ≤ codim S' → φ v ≤ ν.ex φ + p.ξ := by
      by_cases room : p.g ≤ codim S'
      · exact (flat.exists_cheap_row nonneg (fun v => (bounded v).trans hc) room).imp fun v h => ⟨h.1, fun _ => h.2⟩
      · exact (not_forall.1 (mt eq_top_iff'.2 done)).imp fun v h => ⟨h, fun h' => (room h').elim⟩
    have drop : codim (S ⊔ span F (↑(insert v probes) : Set V)) + 1 = codim S' := by
      rw [coe_insert, span_insert, sup_comm (span F {v}), ← sup_assoc, hS', codim_sup_singleton new]
    refine ⟨insert v probes, by omega, ?_⟩
    rw [sum_insert fun h => new (hS' ▸ mem_sup_right (subset_span h))]
    generalize codim (S ⊔ span F (↑(insert v probes) : Set V)) = d at drop
    by_cases room : p.g ≤ d
    · rw [show p.g - d = p.g - codim S' by omega]
      linarith [cheap (by omega)]
    · rw [show p.g - d = p.g - codim S' + 1 by omega, Nat.cast_succ]
      linarith [bounded v]

variable [Finite W]

/-! ## Maps of small rank -/

section SmallRank

variable (flat : Flat F p.β ν) (large : p.D ^ 100 ≤ finrank F V) (small : finrank F W ≤ p.D ^ 5)
variable (ρ : Law Ω) (Z : Ω → V →ₗ[F] W) (Y : Ω → γ) {h : ℝ} (value : ν.ex (fun v => ρ.condEntropy (Z · v) Y) ≤ h)
variable (S : Submodule F V) (known : ∀ ω ∈ ρ.support, ∀ ω' ∈ ρ.support, Y ω = Y ω' → ∀ v ∈ S, Z ω v = Z ω' v)

include flat large small value known

/-- Suppose that `Y` determines the map `Z` on `S`, and that a value of `Z` costs `h` bits on average. Then `n` more
dimensions can be revealed at `h` bits each. -/
theorem exists_cheap_restriction {n : ℕ} (hn : n ≤ finrank F V) : ∃ S' : Submodule F V, codim S' ≤ codim S - n ∧
    ρ.condEntropy (fun ω (v : S') => Z ω v) Y ≤ n * h + 2 * (finrank F V * p.ξ) := by
  obtain ⟨probes, spans, cost⟩ := flat.exists_cheap_probes (φ := fun v => ρ.condEntropy (Z · v) Y)
    (fun v => ρ.condEntropy_nonneg _ _) (fun v => (ρ.condEntropy_le_entropy _ _).trans (p.entropy_small_le small _))
    le_rfl S n
  refine ⟨_, spans, ?_⟩
  calc _ ≤ ρ.condEntropy (fun ω (v : probes) => Z ω v) Y := by
        refine ρ.condEntropy_mono _ _ _ _ fun ω hω ω' hω' same => ⟨same, fun values => funext fun v => ?_⟩
        have : S ⊔ span F (probes : Set V) ≤ LinearMap.ker (Z ω - Z ω') :=
          sup_le (fun v hv => sub_eq_zero.2 (known ω hω ω' hω' same v hv))
            (span_le.2 fun v hv => sub_eq_zero.2 (congrFun values ⟨v, hv⟩))
        exact sub_eq_zero.1 (this v.2)
    _ ≤ ∑ v ∈ probes, ρ.condEntropy (Z · v) Y :=
        (ρ.condEntropy_family_le_sum (fun (v : probes) ω => Z ω v) Y).trans
          (sum_coe_sort probes fun v => ρ.condEntropy (Z · v) Y).le
    _ ≤ _ := by
        linarith [mul_le_mul_of_nonneg_left value n.cast_nonneg, p.pow_le_mul_ξ large 7,
          mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hn) p.ξ_pos.le]

/-- The whole map costs `h` bits for each dimension that is not yet known. -/
theorem condEntropy_le_of_values : ρ.condEntropy Z Y ≤ codim S * h + 2 * (finrank F V * p.ξ) := by
  obtain ⟨S', spans, cost⟩ := exists_cheap_restriction flat large small ρ Z Y value S known (n := codim S) (Nat.sub_le _ _)
  obtain rfl : S' = ⊤ := eq_top_of_finrank_eq (by have := finrank_add_codim S'; omega)
  exact le_trans (ρ.condEntropy_mono _ _ _ _ fun ω _ ω' _ same =>
    ⟨same, fun values => LinearMap.ext fun v => congrFun values ⟨v, mem_top⟩⟩) cost

end SmallRank

/-- The same when nothing is known. -/
theorem entropy_le_of_values (flat : Flat F p.β ν) (large : p.D ^ 100 ≤ finrank F V) (small : finrank F W ≤ p.D ^ 5)
    (ζ : Law (V →ₗ[F] W)) {h : ℝ} (value : ν.ex (fun v => (ζ.map (· v)).entropy) ≤ h) :
    ζ.entropy ≤ finrank F V * (h + 2 * p.ξ) := by
  have := condEntropy_le_of_values flat large small ζ (fun Z => Z) (fun _ => ()) (h := h)
    (by simpa only [Law.condEntropy_const] using value) ⊥ (by simp)
  rw [Law.condEntropy_const, Law.map_id, codim, finrank_bot, Nat.sub_zero] at this
  linarith

/-! ## Maps from one list to another -/

omit [Finite W] in
open Classical in
/-- Once the labels at a spanning set of probes are known, what is left of a map costs two list entries for each blank. -/
private theorem condEntropy_le_blanks (flat : Flat F p.β ν) {Ω : Finset V} {Ω' : Finset W} (short : #Ω ≤ 2 ^ p.D)
    (short' : #Ω' ≤ 2 ^ p.D) (misses : ν.pr (· ∉ Ω) ≤ 1 / 5) (μ : Law (V →ₗ[F] W))
    (misses' : ∀ ψ ∈ μ.support, ν.pr (ψ · ∉ Ω') ≤ 1 / 5) (Θ : Submodule F W) {probes : Finset V}
    (spans : codim (span F (probes : Set V)) = 0) :
    μ.condEntropy (Θ.mkQ ∘ₗ ·) (fun ψ (v : probes) => label Ω' Θ (ψ v)) ≤ 2 * p.D * ∑ v ∈ probes, μ.pr (· v ∉ Ω') := by
  rw [← Law.ex_card_filter, ← Law.ex_const_mul]
  refine (μ.condEntropy_le_ex_logb_card _ _
    (fun seen => {ψ ∈ μ.support | (fun v : probes => label Ω' Θ (ψ v)) = seen}.image (Θ.mkQ ∘ₗ ·))
    fun ψ hψ => mem_image_of_mem _ (mem_filter.2 ⟨hψ, rfl⟩)).trans (μ.ex_mono fun ψ => ?_)
  have missing : codim (span F ((probes.filter (ψ · ∈ Ω') : Finset V) : Set V)) ≤ #{v ∈ probes | ψ v ∉ Ω'} := by
    have sum := finrank_add_le_finrank_add_finrank (span F ((probes.filter (ψ · ∈ Ω') : Finset V) : Set V))
      (span F ((probes.filter (ψ · ∉ Ω') : Finset V) : Set V))
    rw [← span_union, ← coe_union, filter_union_filter_not_eq] at sum
    have := finrank_span_finset_le_card (R := F) (probes.filter (ψ · ∉ Ω'))
    unfold codim Set.finrank at *
    omega
  have pairs : #(Ω ×ˢ Ω'.image Θ.mkQ) ≤ 2 ^ (2 * p.D) := by
    rw [card_product, two_mul, pow_add]
    exact Nat.mul_le_mul short (card_image_le.trans short')
  refine (logb_le_of_le_two_pow ((card_le_of_graph_spanned pairs _ ?_ rfl ?_).trans
    (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ missing)))).trans (by push_cast; rfl)
  · refine forall_mem_image.2 fun χ hχ S proper => ?_
    obtain ⟨v, -, hv⟩ := ν.exists_not_of_pr_lt_one (E := fun v => v ∈ S ∨ v ∉ Ω ∨ χ v ∉ Ω') (by
      linarith [ν.pr_or_le (· ∈ S) fun v => v ∉ Ω ∨ χ v ∉ Ω', ν.pr_or_le (· ∉ Ω) (χ · ∉ Ω'),
        flat.pr_le_of_ne_top proper, misses' χ (mem_filter.1 hχ).1])
    push Not at hv
    exact ⟨v, hv.1, mem_product.2 ⟨hv.2.1, mem_image_of_mem _ hv.2.2⟩⟩
  · refine forall_mem_image.2 fun χ hχ => forall_mem_image.2 fun χ' hχ' => span_le.2 fun v hv => ?_
    rw [mem_coe, mem_filter] at hv
    have e := congrFun (mem_filter.1 hχ).2 ⟨v, hv.1⟩
    have e' := congrFun (mem_filter.1 hχ').2 ⟨v, hv.1⟩
    simp only [label, ite_eq_left hv.2, Option.ite_none_right_eq_some, Option.some.injEq] at e e'
    exact (sub_eq_zero.2 (e.2.trans e'.2.symm) : Θ.mkQ (χ v) - Θ.mkQ (χ' v) = 0)

omit [Finite W] in
/-- A random map that sends nearly all rows from one short list into another has, modulo `Θ`, no more entropy per
dimension than the label of its value at a given random row. -/
theorem entropy_le_of_lists (flat : Flat F p.β ν) (large : p.D ^ 4 ≤ finrank F V) {Ω : Finset V} {Ω' : Finset W}
    (short : #Ω ≤ 2 ^ p.D) (short' : #Ω' ≤ 2 ^ p.D) (misses : ν.pr (· ∉ Ω) ≤ (p.D : ℝ)⁻¹ ^ 2)
    (μ : Law (V →ₗ[F] W)) (misses' : ∀ ψ ∈ μ.support, ν.pr (ψ · ∉ Ω') ≤ (p.D : ℝ)⁻¹ ^ 2) (Θ : Submodule F W) :
    (μ.map fun ψ => Θ.mkQ ∘ₗ ψ).entropy ≤
      finrank F V * (ν.ex (fun v => (μ.map fun ψ => label Ω' Θ (ψ v)).entropy) + 1) := by
  classical
  have D_large := p.D_large_real
  have rare : 10 * p.D * (p.D : ℝ)⁻¹ ^ 2 ≤ 1 := p.mul_le_inv_pow (j := 0) 1 (by linarith) (by positivity) le_rfl
  have fifth : (p.D : ℝ)⁻¹ ^ 2 ≤ 1 / 5 := by
    linarith [mul_le_mul_of_nonneg_right D_large (sq_nonneg (p.D : ℝ)⁻¹)]
  have power (j k : ℕ) (h : j < k) : 6 * (p.D : ℝ) ^ j ≤ (p.D : ℝ) ^ k :=
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans
      (pow_succ' (p.D : ℝ) j ▸ pow_le_pow_right₀ (by linarith) h)
  have label_le (v : V) : (μ.map fun ψ => label Ω' Θ (ψ v)).entropy ≤ (2 * p.D : ℕ) := by
    refine (Law.entropy_le_logb_card_of_subset _ (s := insert none (Ω'.image fun x => some (Θ.mkQ x))) fun y hy => ?_).trans
      (logb_le_of_le_two_pow ((card_insert_le _ _).trans ((card_image_le.trans short').trans_lt
        (Nat.pow_lt_pow_right one_lt_two (by have := p.D_pos; omega)))))
    obtain ⟨ψ, -, rfl⟩ := Law.mem_support_map.1 hy
    unfold label
    split_ifs with h
    exacts [mem_insert_of_mem (mem_image_of_mem _ h), mem_insert_self _ _]
  -- A probe costs the entropy of its label, and `2 D` bits more if that is a blank.
  obtain ⟨probes, spans, cost⟩ := flat.exists_cheap_probes (c := 4 * p.D)
    (φ := fun v => (μ.map fun ψ => label Ω' Θ (ψ v)).entropy + 2 * p.D * μ.pr (· v ∉ Ω'))
    (fun v => add_nonneg (Law.entropy_nonneg _) (mul_nonneg (by linarith) (μ.pr_nonneg _)))
    (fun v => by
      have := label_le v
      push_cast at this
      linarith [mul_le_mul_of_nonneg_left (μ.pr_le_one (· v ∉ Ω')) p.D_pos_real.le])
    (by linarith [power 1 6 (by decide)]) ⊥ (finrank F V)
  have blanks : ν.ex (fun v => μ.pr (· v ∉ Ω')) ≤ (p.D : ℝ)⁻¹ ^ 2 :=
    (ν.ex_comm μ _).trans_le (μ.ex_le_const_support misses')
  have rest := condEntropy_le_blanks flat short short' (misses.trans fifth) μ (fun ψ hψ => (misses' ψ hψ).trans fifth) Θ
    (probes := probes) (by rw [bot_sup_eq] at spans; simpa [codim] using spans)
  have labels := (μ.entropy_family_le_sum fun (v : probes) ψ => label Ω' Θ (ψ v)).trans
    (sum_coe_sort probes fun v => (μ.map fun ψ => label Ω' Θ (ψ v)).entropy).le
  have chain := μ.entropy_sub_entropy_le_condEntropy (Θ.mkQ ∘ₗ ·) fun ψ (v : probes) => label Ω' Θ (ψ v)
  rw [sum_add_distrib, ← mul_sum, Law.ex_add, Law.ex_const_mul] at cost
  have extra : 2 * p.D * ν.ex (fun v => μ.pr (· v ∉ Ω')) + p.ξ ≤ 1 / 3 := by
    linarith [mul_le_mul_of_nonneg_left blanks p.D_pos_real.le, p.ξ_le]
  have large : (p.D : ℝ) ^ 4 ≤ finrank F V := by exact_mod_cast large
  linarith [mul_le_mul_of_nonneg_left extra (finrank F V).cast_nonneg, power 2 4 (by decide)]

end RandomShortening
