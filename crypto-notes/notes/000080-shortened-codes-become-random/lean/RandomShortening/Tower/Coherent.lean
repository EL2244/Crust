import Shared.Complexity.Math.Counting
import RandomShortening.Tower.Definitions
import RandomShortening.Tower.Sizes

/-!
# Making the small subspaces fit together

Each layer of a tower is taken modulo a small subspace, and at first these have nothing to do with one another. We would
like every map to send one into the next. Fixing the image of an arbitrary vector would throw away too many maps, but
fixing the image of a list entry that lands on the next list is cheap. So we replace each subspace by the span of a few such
entries, add the images of those from above, and keep the maps that agree on them with one popular map.
-/

noncomputable section

namespace RandomShortening

open Finset Module Submodule

variable {F : Type} [Field F] {p : Params F} {e K ω : ℕ} {δ f h s : ℝ}

/-- The maps of the tower respect its small subspaces, and its layers are large. -/
structure Tower.Coherent (T : Tower p e δ f h s) : Prop where
  respects : ∀ j < p.m, ∀ ψ ∈ T.maps j, ∀ x ∈ T.Θ j, ψ x ∈ T.Θ (j + 1)
  large : ∀ j ≤ p.m, p.D ^ 100 ≤ T.dim j
  excess_small : ∀ j ≤ p.m, e * p.D ^ 4 ≤ T.dim j

open Classical in
/-- Some map is popular: whichever few listed values of it are fixed, many other maps have the same. -/
theorem exists_popular_map {Ψ : Finset (Map F K ω)} (nonempty : Ψ.Nonempty) (pairs : Finset ((Fin K → F) × (Fin ω → F)))
    (n : ℕ) : ∃ ψ₀ ∈ Ψ, ∀ B : Finset (Fin K → F), #B ≤ n → (∀ x ∈ B, (x, ψ₀ x) ∈ pairs) →
      #Ψ ≤ #{ψ ∈ Ψ | ∀ x ∈ B, ψ x = ψ₀ x} * (#pairs + 1) ^ n := by
  by_contra! none
  choose! B few listed unpopular using none
  let graph (ψ : Map F K ω) := (B ψ).image fun x => (x, ψ x)
  obtain ⟨ψ₀, hψ₀, most⟩ := Ψ.exists_max_image (fun ψ₀ => #{ψ ∈ Ψ | graph ψ = graph ψ₀}) nonempty
  refine (unpopular ψ₀ hψ₀).not_ge ((card_le_mul_card_image (f := graph) Ψ _ (forall_mem_image.2 most)).trans
    (Nat.mul_le_mul (card_le_card fun ψ hψ => ?_)
      ((card_le_card ?_).trans (Complexity.card_filter_powerset_card_le pairs n))))
  · rw [mem_filter] at hψ ⊢
    refine ⟨hψ.1, fun x hx => ?_⟩
    obtain ⟨y, -, same⟩ := mem_image.1 (hψ.2.ge (mem_image_of_mem _ hx))
    exact (Prod.mk.inj same).1 ▸ (Prod.mk.inj same).2
  · exact image_subset_iff.2 fun ψ hψ =>
      mem_filter.2 ⟨mem_powerset.2 (image_subset_iff.2 (listed ψ hψ)), card_image_le.trans (few ψ hψ)⟩

/-- Keeping a `2⁻ᴷ` fraction of a spread set costs one bit per dimension. -/
theorem Spread.of_subset {Ψ Ψ' : Finset (Map F K ω)} (spread : Spread p h s Ψ) (sub : Ψ' ⊆ Ψ) (many : #Ψ ≤ #Ψ' * 2 ^ K) :
    Spread p (h - 1) (s - 1) Ψ' := by
  classical
  have transfer {b : ℝ} {ψ₀ U} (small : #(agreeing Ψ ψ₀ U) * (2 : ℝ) ^ (b * K) ≤ #Ψ) :
      #(agreeing Ψ' ψ₀ U) * (2 : ℝ) ^ ((b - 1) * K) ≤ #Ψ' := by
    rw [sub_mul, one_mul, Real.rpow_sub two_pos, Real.rpow_natCast, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_card ?_)) (by positivity))
      (small.trans (by exact_mod_cast many))
    exact filter_subset_filter _ sub
  exact ⟨card_pos.1 (Nat.pos_of_mul_pos_right ((card_pos.2 spread.nonempty).trans_le many)),
    fun ψ₀ U hU => transfer (spread.modulo_small ψ₀ U hU), fun ψ₀ U hU => transfer (spread.modulo_large ψ₀ U hU)⟩

/-- So some member of a spread set can have any few listed values fixed, at the cost of one bit per dimension. -/
theorem Spread.exists_popular {Ψ : Finset (Map F K ω)} (spread : Spread p h s Ψ) {Ω : Finset (Fin K → F)}
    {Ω' : Finset (Fin ω → F)} (short : #Ω ≤ 2 ^ p.D) (short' : #Ω' ≤ 2 ^ p.D) (room : e * p.D ^ 3 ≤ K) :
    ∃ ψ₀ ∈ Ψ, ∀ B ⊆ Ω, #B ≤ e * p.D → (∀ x ∈ B, ψ₀ x ∈ Ω') →
      ∃ Ψ' ⊆ Ψ, Spread p (h - 1) (s - 1) Ψ' ∧ ∀ ψ ∈ Ψ', ∀ x ∈ B, ψ x = ψ₀ x := by
  classical
  have pairs : #(Ω ×ˢ Ω') < 2 ^ (p.D * p.D) := by
    rw [card_product]
    refine (Nat.mul_le_mul short short').trans_lt ?_
    rw [← pow_add, ← two_mul]
    exact Nat.pow_lt_pow_right one_lt_two (Nat.mul_lt_mul_of_pos_right (by have := p.D_large; omega) p.D_pos)
  have cheap : (#(Ω ×ˢ Ω') + 1) ^ (e * p.D) ≤ 2 ^ K :=
    calc _ ≤ (2 ^ (p.D * p.D)) ^ (e * p.D) := Nat.pow_le_pow_left pairs _
      _ = 2 ^ (e * p.D ^ 3) := by rw [← pow_mul]; congr 1; ring
      _ ≤ _ := Nat.pow_le_pow_right two_pos room
  obtain ⟨ψ₀, hψ₀, popular⟩ := exists_popular_map spread.nonempty (Ω ×ˢ Ω') (e * p.D)
  refine ⟨ψ₀, hψ₀, fun B sub few listed => ?_⟩
  have many := (popular B few fun x hx => mem_product.2 ⟨sub hx, listed x hx⟩).trans (Nat.mul_le_mul_left _ cheap)
  exact ⟨_, filter_subset _ _, spread.of_subset (filter_subset _ _) many, fun ψ hψ => (mem_filter.1 hψ).2⟩

/-- Labels for a part `G` of the list, modulo a subspace that identifies as much of `G` as before, cost one bit more. -/
theorem entropy_label_le_of_subset {V : Type} [AddCommGroup V] [Module F V] (ν : Law V) {G Ω : Finset V} (sub : G ⊆ Ω)
    {Θ Θ' : Submodule F V} (coarser : ∀ x ∈ G, ∀ y ∈ G, x - y ∈ Θ → x - y ∈ Θ') :
    (ν.map (label G Θ')).entropy ≤ (ν.map (label Ω Θ)).entropy + 1 := by
  classical
  have bit : (ν.map fun x => decide (x ∈ G)).entropy ≤ (1 : ℕ) := Law.entropy_le_of_card_le _ (by simp)
  refine le_trans (ν.entropy_map_mono _ (fun x => (label Ω Θ x, decide (x ∈ G))) fun x _ y _ same => ?_)
    ((ν.entropy_pair_le _ _).trans (by simpa using bit))
  rw [Prod.mk.injEq, decide_eq_decide] at same
  by_cases hx : x ∈ G
  · have hy := same.2.1 hx
    simp only [label, ite_eq_left hx, ite_eq_left hy, ite_eq_left (sub hx), ite_eq_left (sub hy), Option.some.injEq] at same ⊢
    exact (Submodule.Quotient.eq _).2 (coarser x hx y hy ((Submodule.Quotient.eq _).1 same.1))
  · simp only [label, ite_eq_right hx, ite_eq_right (mt same.2.2 hx)]

namespace Tower

variable (T : Tower p e δ f h s) (ψ₀ : ∀ j, Map F (T.dim j) (T.dim (j + 1)))

open Classical in
/-- The entries at layer `j` that stay on the lists for `n` more layers, under the maps `ψ₀`. -/
def lasting : (n j : ℕ) → Finset (Fin (T.dim j) → F)
  | 0, j => T.list j
  | n + 1, j => {x ∈ T.list j | ψ₀ j x ∈ lasting n (j + 1)}

theorem lasting_subset (n j : ℕ) : T.lasting ψ₀ n j ⊆ T.list j := by
  cases n <;> simp [lasting]

theorem map_mem_lasting {j : ℕ} (hj : j < p.m) {x} (hx : x ∈ T.lasting ψ₀ (p.m - j) j) :
    ψ₀ j x ∈ T.lasting ψ₀ (p.m - (j + 1)) (j + 1) := by
  classical
  rw [show p.m - j = p.m - (j + 1) + 1 by omega, lasting, mem_filter] at hx
  exact hx.2

theorem pr_not_lasting_le (chosen : ∀ j < p.m, ψ₀ j ∈ T.maps j) {n j : ℕ} (hj : j + n ≤ p.m) {ν} (hν : ν ∈ T.rows j) :
    ν.pr (· ∉ T.lasting ψ₀ n j) ≤ (n + 1) * δ := by
  classical
  induction n generalizing j with
  | zero => simpa [lasting] using T.misses j hj ν hν
  | succ n ih =>
    have later : ν.pr (ψ₀ j · ∉ T.lasting ψ₀ n (j + 1)) ≤ (n + 1) * δ :=
      ih (by omega) (T.feeds j (by omega) ν hν (Law.pure (ψ₀ j)) (by simpa using chosen j (by omega)))
    refine (ν.pr_le_add fun x hx => not_and_or.1 (mt mem_filter.2 (by rwa [lasting] at hx))).trans
      ((add_le_add (T.misses j (by omega) ν hν) later).trans_eq ?_)
    push_cast
    ring

/-- A few lasting entries at each layer, which do the work of its subspace and include the images of those above. -/
theorem exists_frame : ∃ B : ∀ j, Finset (Fin (T.dim j) → F), ∀ j ≤ p.m,
    B j ⊆ T.lasting ψ₀ (p.m - j) j ∧ #(B j) ≤ 2 * e * (j + 1) ∧ (∀ x ∈ B j, ψ₀ j x ∈ B (j + 1)) ∧
      ∀ x ∈ T.lasting ψ₀ (p.m - j) j, ∀ y ∈ T.lasting ψ₀ (p.m - j) j, x - y ∈ T.Θ j → x - y ∈ span F (B j : Set _) := by
  classical
  choose C sub few replaces using fun j => exists_small_span (T.lasting ψ₀ (p.m - j) j : Set (Fin (T.dim j) → F)) (T.Θ j)
  let B (j : ℕ) : Finset (Fin (T.dim j) → F) := j.rec (C 0) fun j above => C (j + 1) ∪ above.image (ψ₀ j)
  have own (j) : C j ⊆ B j := by cases j; exacts [le_rfl, subset_union_left]
  refine ⟨B, fun j hj => and_assoc.1 ⟨?_, fun x hx => mem_union_right _ (mem_image_of_mem _ hx),
    fun x hx y hy same => span_mono (coe_subset.2 (own j)) (replaces j x hx y hy same)⟩⟩
  have few (j) (hj : j ≤ p.m) : #(C j) ≤ 2 * e := (few j).trans (Nat.mul_le_mul_left 2 (T.excess j hj))
  induction j with
  | zero => exact ⟨sub 0, (few 0 hj).trans (by omega)⟩
  | succ j ih =>
    obtain ⟨lasts, small⟩ := ih (by omega)
    refine ⟨union_subset (sub _) (image_subset_iff.2 fun x hx => T.map_mem_lasting ψ₀ hj (lasts hx)), ?_⟩
    rw [Nat.mul_succ, add_comm _ (2 * e)]
    exact (card_union_le _ _).trans (add_le_add (few _ hj) (card_image_le.trans small))

/-- **Every tower contains a coherent one** that is hardly less crowded. -/
theorem exists_coherent (T : Tower p e ((p.D : ℝ)⁻¹ ^ 50) f h s) (he : 1 ≤ e) (large : ∀ j ≤ p.m, e * p.D ^ 100 ≤ T.dim j) :
    ∃ T' : Tower p (e * p.D) ((p.D : ℝ)⁻¹ ^ 40) (f + 1) (h - 1) (s - 1), T'.Coherent := by
  have m_le : 2 * (p.m + 1) ≤ p.D := by have := p.sizes; unfold Params.m; omega
  have room {j} (hj : j ≤ p.m) (k) (hk : k ≤ 100) : e * p.D ^ k ≤ T.dim j :=
    (Nat.mul_le_mul_left e (Nat.pow_le_pow_right p.D_pos hk)).trans (large j hj)
  choose! ψ₀ chosen popular using fun j (hj : j < p.m) =>
    (T.spread j hj).exists_popular (T.short j hj.le) (T.short (j + 1) hj) (room hj.le 3 (by decide))
  obtain ⟨B, frame⟩ := T.exists_frame ψ₀
  choose lasts few closed replaces using frame
  replace few (j) (hj : j ≤ p.m) : #(B j) ≤ e * p.D :=
    (few j hj).trans (by rw [mul_comm 2, mul_assoc]; exact Nat.mul_le_mul_left e (by omega))
  choose! maps sub spread agree using fun j (hj : j < p.m) =>
    popular j hj (B j) ((lasts j hj.le).trans (T.lasting_subset ψ₀ _ _)) (few j hj.le) fun x hx =>
      T.lasting_subset ψ₀ _ _ (T.map_mem_lasting ψ₀ hj (lasts j hj.le hx))
  have rare (j : ℕ) : ((p.m - j : ℕ) + 1) * (p.D : ℝ)⁻¹ ^ 50 ≤ (p.D : ℝ)⁻¹ ^ 40 := by
    have : ((p.m - j : ℕ) + 1 : ℝ) ≤ p.D := by exact_mod_cast (by omega : p.m - j + 1 ≤ p.D)
    exact p.mul_le_inv_pow (n := 50) 1 (by linarith only [this, p.D_pos_real]) (by positivity) le_rfl
  refine ⟨{ dim := T.dim, rows := T.rows, top := T.top, flat := T.flat, maps, spread
            list j := T.lasting ψ₀ (p.m - j) j
            Θ j := span F (B j : Set (Fin (T.dim j) → F))
            feeds j hj ν hν μ hμ := T.feeds j hj ν hν μ (hμ.trans (sub j hj))
            onto j hj ψ hψ := T.onto j hj ψ (sub j hj hψ)
            short j hj := (card_le_card (T.lasting_subset ψ₀ _ _)).trans (T.short j hj)
            excess j hj := (finrank_span_finset_le_card (B j)).trans (few j hj)
            misses j hj ν hν := (T.pr_not_lasting_le ψ₀ chosen (Nat.add_sub_cancel' hj).le hν).trans (rare j)
            entropy j hj ν hν := (entropy_label_le_of_subset ν (T.lasting_subset ψ₀ _ _) (replaces j hj)).trans
              (add_le_add (T.entropy j hj ν hν) le_rfl) },
    fun j hj ψ hψ => ?_, fun j hj => le_trans (Nat.le_mul_of_pos_left (p.D ^ 100) he) (large j hj),
    fun j hj => le_trans (le_of_eq (by ring)) (room hj 5 (by decide))⟩
  refine span_le (p := (span F (B (j + 1) : Set (Fin (T.dim (j + 1)) → F))).comap ψ) |>.2 fun x hx => subset_span ?_
  exact (agree j hj ψ hψ x hx).symm ▸ closed j hj.le x hx

end Tower

end RandomShortening
