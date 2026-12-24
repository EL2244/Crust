import ReversibleCircuits.Line
/-!
# The comparison with other shallow circuits (end of Section 2.5)

If random circuits of depth `D` have gap `c`, then a random gate has gap at least `c / (2 D² n)`. If their gates lie within three
adjacent wires, then a random gate on adjacent wires has gap at least `c / (6 D² n)`.
-/
noncomputable section
namespace ReversibleCircuits
open Equiv Function Finset Matrix

variable {n t D : ℕ} {μ : RandomPerm n} {c : ℝ} {allowed : Finset (Fin n) → Prop}

/-- Disjoint sets of wires on which gates are allowed. -/
structure IsLayout (allowed : Finset (Fin n) → Prop) (𝒮 : Finset (Finset (Fin n))) : Prop where
  allowed : ∀ S ∈ 𝒮, S.Nonempty ∧ allowed S
  disjoint : ∀ S ∈ 𝒮, ∀ T ∈ 𝒮, S ≠ T → Disjoint S T

/-- `π` is a product of `D` layers, each of them a product of gates on disjoint sets of wires. -/
def HasDepth (allowed : Finset (Fin n) → Prop) (D : ℕ) (π : Perm (Str n)) : Prop :=
  ∃ L : Fin D → Perm (Str n), (∀ i, ∃ 𝒮, IsLayout allowed 𝒮 ∧ L i ∈ 𝒮.sup actingOn) ∧ π = (List.ofFn L).prod

theorem actingOn_mono {S T : Finset (Fin n)} (h : S ⊆ T) : actingOn S ≤ actingOn T := fun π hπ => by
  simpa using conj_mem_actingOn (τ := 1) h π hπ

theorem moved_prod_le (f : Tuple n t → ℝ) (L : Fin D → Perm (Str n)) : moved f (List.ofFn L).prod ≤ ∑ i, moved f (L i) := by
  induction D with
  | zero => simp [moved_one]
  | succ D ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]
    exact (moved_mul_le ..).trans (add_le_add le_rfl (ih _))

/-- At most `#A` of the sets lie in `A`. -/
theorem IsLayout.card_le {𝒮 𝒯 : Finset (Finset (Fin n))} (h : IsLayout allowed 𝒮) (sub : 𝒯 ⊆ 𝒮) {A : Finset (Fin n)}
    (inside : ∀ S ∈ 𝒯, S ⊆ A) : #𝒯 ≤ #A :=
  (card_le_card_biUnion (f := id) (fun S hS T hT => h.disjoint S (sub hS) T (sub hT)) fun S hS => (h.allowed S (sub hS)).1).trans
    (card_le_card (biUnion_subset.2 inside))

/-- Let `g ω` be random biases of length `ℓ`, from which the gates of any layer remove at most `B` on average. -/
theorem le_of_hasDepth (depth : ∀ π ∈ μ.support, HasDepth allowed D π) (gap : c ≤ spectralGap μ t) {Ω : Type} (ν : Law Ω)
    {g : Ω → Tuple n t → ℝ} {ℓ B : ℝ} (bias : ∀ ω, IsBias (g ω)) (length : ∀ ω, l2Norm (g ω) = ℓ)
    (removes : ∀ 𝒮, IsLayout allowed 𝒮 → ∑ S ∈ 𝒮, (ν.ex fun ω => loss (actingOn S) (g ω) ^ 2) ≤ B) :
    c * ℓ ^ 2 ≤ 2 * D ^ 2 * B := by
  have far (ω) : 2 * (c * ℓ ^ 2) ≤ μ.ex fun π => moved (g ω) π ^ 2 := by
    have kept : g ω ⬝ᵥ transition μ t *ᵥ g ω ≤ l2Norm (g ω) * ((1 - c) * l2Norm (g ω)) := by
      grw [dotProduct_le_l2Norm_mul, (bias ω).l2Norm_step_le, le_sub_comm.1 gap]
    have := dotProduct_sub_transition μ (g ω)
    rw [dotProduct_self_eq_l2Norm_sq] at this
    rw [length] at this kept
    linarith
  suffices ∀ π ∈ μ.support, (ν.ex fun ω => moved (g ω) π ^ 2) ≤ D * (D * (4 * B)) by
    linarith [ν.const_le_ex far, Law.ex_comm ν μ fun ω π => moved (g ω) π ^ 2, μ.ex_le_const_support this]
  intro π hπ
  obtain ⟨L, layers, rfl⟩ := depth π hπ
  have each (i) : (ν.ex fun ω => moved (g ω) (L i) ^ 2) ≤ 4 * B := by
    obtain ⟨𝒮, layout, mem⟩ := layers i
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (removes 𝒮 layout) zero_le_four)
    rw [← Law.ex_sum, ← Law.ex_const_mul]
    refine ν.ex_mono fun ω => (pow_le_pow_left₀ (moved_nonneg ..) (moved_le_two_mul_loss mem) 2).trans ?_
    linarith [sq_loss_le_sum (f := g ω) (Γ := actingOn) fun S hS T hT ne => actingOn_commute (layout.disjoint S hS T hT ne)]
  calc _ ≤ ν.ex fun ω => D * ∑ i, moved (g ω) (L i) ^ 2 := ν.ex_mono fun ω =>
        (pow_le_pow_left₀ (moved_nonneg ..) (moved_prod_le _ L) 2).trans (sq_sum_le_card_mul_sum_sq.trans_eq (by simp))
    _ ≤ _ := by
        rw [Law.ex_const_mul, Law.ex_sum]
        exact mul_le_mul_of_nonneg_left ((sum_le_card_nsmul _ _ _ fun i _ => each i).trans_eq (by simp)) D.cast_nonneg

theorem div_le_one_of_le_spectralGap (gap : c ≤ spectralGap μ t) (k : ℕ) : c / k ≤ 1 := by
  have : c ≤ 1 := gap.trans (sub_le_self _ (biasNorm_nonneg ..))
  rcases k.eq_zero_or_pos with rfl | pos
  · simp
  · exact div_le_one_of_le₀ (this.trans (mod_cast pos)) k.cast_nonneg

/-- **The comparison, for gates on any three wires or fewer.** -/
theorem le_spectralGap_allToAll_of_hasDepth (hn : 3 ≤ n) (depth : ∀ π ∈ μ.support, HasDepth (#· ≤ 3) D π)
    (gap : c ≤ spectralGap μ t) : c / (2 * D ^ 2 * n) ≤ spectralGap (allToAll n) t := by
  have := nonempty_triple hn
  rw [allToAll_eq]
  refine le_spectralGap (mod_cast div_le_one_of_le_spectralGap gap (2 * D ^ 2 * n)) fun f hf => ?_
  have key := le_of_hasDepth depth gap (unif (Perm (Fin n))) (B := n * meanLoss ⊤ f) (fun τ => hf.smul_tuple (relabel τ))
    (fun τ => l2Norm_smul_tuple _ f) fun 𝒮 layout => by
      refine (sum_le_card_nsmul _ _ (meanLoss ⊤ f) fun S hS => ?_).trans ?_
      · obtain ⟨T, sub, card⟩ := exists_superset_card_eq (layout.allowed S hS).2 (by simpa using hn)
        let w : Triple n := (T.orderEmbOfFin card).toEmbedding
        have inside : actingOn S ≤ gatesAt ⊤ w := by
          rw [gatesAt_top, show wires w = T from T.map_orderEmbOfFin_univ card]
          exact actingOn_mono sub
        exact (Law.ex_mono _ fun τ => sq_loss_mono inside).trans (ex_relabel_le le_rfl w f)
      · rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (mod_cast (layout.card_le Subset.rfl fun _ _ => subset_univ _).trans_eq (card_fin n))
          (meanLoss_nonneg ..)
  simp only [meanLoss, gatesAt_top] at key
  rw [div_mul_eq_mul_div]
  exact div_le_of_le_mul₀ (by positivity) (Law.ex_nonneg _ _ fun _ => sq_nonneg _) (by linarith)

/-- **The comparison, for gates within three adjacent wires.** -/
theorem le_spectralGap_nearestNeighbour_of_hasDepth (hn : 3 ≤ n)
    (depth : ∀ π ∈ μ.support, HasDepth (fun S => ∃ l, S ⊆ wires (adjacent l)) D π) (gap : c ≤ spectralGap μ t) :
    c / (6 * D ^ 2 * n) ≤ spectralGap (nearestNeighbour n) t := by
  have : Nonempty (Fin (n - 2)) := ⟨⟨0, by omega⟩⟩
  rw [nearestNeighbour_eq]
  refine le_spectralGap (mod_cast div_le_one_of_le_spectralGap gap (6 * D ^ 2 * n)) fun f hf => ?_
  have key := le_of_hasDepth depth gap (.pure ()) (B := 3 * ∑ l, loss (brick l) f ^ 2) (fun _ => hf) (fun _ => rfl)
    fun 𝒮 layout => by
      choose! l hl using fun S hS => (layout.allowed S hS).2
      rw [← sum_fiberwise 𝒮 l, mul_sum]
      refine sum_le_sum fun k _ => (sum_le_card_nsmul _ _ (loss (brick k) f ^ 2) fun S hS => ?_).trans ?_
      · exact sq_loss_mono (actingOn_mono ((mem_filter.1 hS).2 ▸ hl S (mem_filter.1 hS).1))
      · rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have := layout.card_le (filter_subset (l · = k) 𝒮) (A := wires (adjacent k)) fun S hS =>
          (mem_filter.1 hS).2 ▸ hl S (mem_filter.1 hS).1
        exact_mod_cast this.trans_eq (by simp [wires])
  have mean := sum_eq_card_mul_ex_unif fun l : Fin (n - 2) => loss (brick l) f ^ 2
  have nonneg : 0 ≤ (unif (Fin (n - 2))).ex fun l => loss (brick l) f ^ 2 := Law.ex_nonneg _ _ fun _ => sq_nonneg _
  have fewer : (Fintype.card (Fin (n - 2)) : ℝ) ≤ n := by simp
  rw [div_mul_eq_mul_div]
  refine div_le_of_le_mul₀ (by positivity) nonneg (key.trans ?_)
  change _ ≤ ((unif _).ex fun l => loss (brick l) f ^ 2) * _
  grw [mean, fewer]
  linarith

/-- Brickwork is an example: it has depth 3, with gates on adjacent wires. -/
theorem hasDepth_brickwork : ∀ π ∈ (brickwork n).support, HasDepth (fun S => ∃ l, S ⊆ wires (adjacent l)) 3 π := by
  have closed {G : Subgroup (Perm (Str n))} (L : List (RandomPerm n)) (h : ∀ μ ∈ L, ∀ π ∈ μ.support, π ∈ G) :
      ∀ π ∈ (inSequence L).support, π ∈ G := by
    induction L with
    | nil => simp [inSequence]
    | cons μ L ih =>
      simp only [inSequence, Law.mem_support_bind, Law.mem_support_map]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact G.mul_mem (ih (fun ν hν => h ν (List.mem_cons_of_mem _ hν)) b hb) (h μ List.mem_cons_self a ha)
  have each (k) (π) (hπ : π ∈ (layer n k).support) :
      ∃ 𝒮, IsLayout (fun S => ∃ l, S ⊆ wires (adjacent l)) 𝒮 ∧ π ∈ 𝒮.sup actingOn := by
    refine ⟨image (fun l => wires (adjacent l)) {l : Fin (n - 2) | l.val % 3 = k}, ⟨?_, ?_⟩, closed _ ?_ π hπ⟩
    · simp only [forall_mem_image]
      exact fun l _ => ⟨⟨_, mem_wires.2 ⟨0, rfl⟩⟩, l, Subset.rfl⟩
    · simp only [forall_mem_image, mem_filter, disjoint_left, mem_wires_adjacent]
      intro l hl l' hl' ne u
      have : l.val ≠ l'.val := fun e => ne (by rw [Fin.ext e])
      omega
    · simp only [List.forall_mem_map, List.mem_filter, randomGateAt_eq, uniformIn, mem_support_law]
      rintro l hl _ ⟨σ, rfl⟩
      exact le_sup (f := actingOn) (mem_image_of_mem _ (by simpa using hl)) σ.2
  simp only [brickwork, inSequence, Law.mem_support_bind, Law.mem_support_map, Law.support_pure, mem_singleton]
  rintro _ ⟨a, ha, _, ⟨b, hb, _, ⟨c, hc, _, rfl, rfl⟩, rfl⟩, rfl⟩
  refine ⟨![c, b, a], fun i => ?_, by simp [mul_assoc]⟩
  fin_cases i
  exacts [each 2 c hc, each 1 b hb, each 0 a ha]

end ReversibleCircuits
