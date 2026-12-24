import OptimalRounds.Sparse.ThreeRounds.Constants
import OptimalRounds.Sparse.ThreeRounds.Faults
import OptimalRounds.Sparse.ThreeRounds.Merging
import OptimalRounds.Sparse.ThreeRounds.Overlap

/-!
# Four layers of keys leave only mostly mixed functions (Lemma 12.7)

The patches fall into a constant number of families, within each of which they are far apart. The truncation for one
family hardly changes `Y f`, and so neither do all of them in turn. But the truncations visit every patch, at a small
charge. Hence `Y f` is nearly a sum of terms with few faults, and each such term is mixed on one giant set.
-/

noncomputable section
namespace OptimalRounds.Sparse
open Equiv Filter Finset ColumnGraph AESIndependence

section
variable {Pos W E : Type} [Fintype Pos] [DecidableEq Pos] [Fintype W] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `v` is mixed on all but at most `m / D` words. -/
def MostlyMixed (ρ : OrthRep (Perm (Pos → W)) E) (m D : ℕ) (v : E) : Prop :=
  ∃ K : Finset Pos, D * #Kᶜ ≤ m ∧ ρ.Fixed (altOn W K) v

variable [DecidableEq W] [Nonempty W] {m a σ r Δ D κ : ℕ} [NeZero a] {H : ColumnGraph Pos m a} {η : ℝ}
  {ρ : OrthRep (Perm (Pos → W)) E} {layers : List (Subgroup (Perm (Pos → W)))}
  (five : 5 ≤ Fintype.card W) (P : Patches H σ r)
include five

/-- **Step 5.** -/
theorem Patches.gentle (merge : OverlapsMerge ρ σ η) (hη : 0 ≤ η) (hΔ : Δ = (a ^ 2) ^ (2 * r)) :
    Gentle ρ (fun c => altOn W (P.patch c)) Δ (Δ * η) where
  nonneg := by positivity
  spoils_few c := ⟨H.ball (2 * r) c, mem_ball_self, hΔ ▸ card_ball_le,
    fun _ far => normalizes_of_disjoint (P.disjoint far) altOn_le altOn_le⟩
  spoils_none := hΔ ▸ merge.gentle hη five P

/-- **Step 6.** A function that is mixed on almost every patch is mixed on almost all words. -/
theorem Patches.mostlyMixed {n : ℕ} (hD : 3 ≤ D * a) (expands : H.EdgeExpansion (D * a) κ) (few : (κ * a + 2) * n < m)
    (v : E) (h : FewFaults ρ (fun c => altOn W (P.patch c)) univ n v) : MostlyMixed ρ m D v := by
  obtain ⟨faults, small, mixed⟩ := h
  obtain ⟨C, giant, fixed⟩ := exists_giant (U := ρ.stabilizer v) (faults := faults) five hD expands
    (by rw [← mul_assoc, ← add_mul]; exact (Nat.mul_le_mul_left _ small).trans_lt few)
    fun c sound => (altOn_mono (P.covers c)).trans (OrthRep.fixed_iff_le.1 (mixed c (mem_univ c) sound))
  exact ⟨H.words C, by rwa [words_compl, card_words, ← mul_assoc], OrthRep.fixed_iff_le.2 fixed⟩

/-- **Steps 3 and 4.** If no patch in `S` is near more than `Q` of them, then `Q` truncations visit all of `S`. -/
theorem FourLayers.visit (keys : FourLayers H layers) (gentle : Gentle ρ (fun c => altOn W (P.patch c)) Δ η)
    {x : ℝ} (hx : 1 ≤ x) (j : ℕ) (f : E) (Q : ℕ) (S : Finset (Fin m)) (thin : ∀ c ∈ S, #(S ∩ H.ball (2 * r) c) ≤ Q) :
    ∃ g, ‖sweep ρ layers f - g‖ ≤ Q * (ballFactor (Fintype.card W) a r ^ j * ‖f‖) ∧
      Charged ρ (fun c => altOn W (P.patch c)) Δ S g ((x ^ j) ^ Q * (1 + 2 * η + 2 / x) ^ #S * ‖f‖) := by
  induction Q generalizing S with
  | zero =>
    obtain rfl : S = ∅ := eq_empty_of_forall_notMem fun c hc =>
      (thin c hc).not_gt (Finset.card_pos.2 ⟨c, mem_inter.2 ⟨hc, mem_ball_self⟩⟩)
    exact ⟨sweep ρ layers f, by simp, (charged_empty _).mono (by simpa using norm_sweep_le ρ layers f)⟩
  | succ Q ih =>
    -- Take a net as the last family. Without it, every patch has one neighbour fewer.
    obtain ⟨net, sub, apart, dense⟩ := H.exists_net (2 * r) S
    obtain ⟨g, near, charged⟩ := ih (S \ net) fun c hc => by
      obtain ⟨c', mem, close⟩ := dense c (sdiff_subset hc)
      refine Nat.le_of_lt_succ ((card_lt_card ?_).trans_le (thin c (sdiff_subset hc)))
      exact (ssubset_iff_of_subset (inter_subset_inter_right sdiff_subset)).2
        ⟨c', by simp [sub mem, close], by simp [mem]⟩
    have far : net.toList.Pairwise fun c c' => c' ∉ H.ball (2 * r) c :=
      List.Pairwise.imp_of_mem (fun h h' => mt (apart _ (mem_toList.1 h) _ (mem_toList.1 h'))) net.nodup_toList
    refine ⟨truncation (P.mix ρ) net.toList j g, ?_, ?_⟩
    · have contracts := norm_truncation_le (P := P.mix ρ) (fun _ => ρ.isProjection _)
        (far.imp fun far => commute_avg ρ (P.disjoint far) altOn_le altOn_le) j (sweep ρ layers f - g)
      refine (norm_sub_le_norm_sub_add_norm_sub _ (truncation (P.mix ρ) net.toList j (sweep ρ layers f)) _).trans ?_
      rw [← map_sub (truncation _ _ _), Nat.cast_succ]
      linarith [keys.mostly_mixed ρ five P far j f]
    · have next := gentle.charged_truncation charged hx net.toList j
      rw [toList_toFinset, union_sdiff_of_subset sub, length_toList] at next
      refine next.mono (le_of_eq ?_)
      rw [← card_sdiff_add_card_eq_card sub]
      generalize 1 + 2 * η + 2 / x = base
      ring

end

/-- **Lemma 12.7**, for any four groups of keys with the local generation property, in any representation. -/
theorem four_layers_decompose {a b D : ℕ} (ha : 4 ≤ a) (hb : 3 ≤ b) (hD : 0 < D) (Γ κ : ℕ) {w : ℝ} (hw : 1 < w) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ ∀ᶠ m in atTop, ∀ (Pos : Type) [Fintype Pos] [DecidableEq Pos] (H : ColumnGraph Pos m a),
      H.LocalSparsity Γ → H.EdgeExpansion (D * a) κ → ∀ layers, FourLayers (W := Word b) H layers →
        ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ρ : OrthRep (Perm (State Pos b)) E) (f : E),
          Decomposes (MostlyMixed ρ m D) (w ^ m * ‖f‖) (τ ^ m * ‖f‖) (sweep ρ layers f) := by
  have a_pos : 0 < a := by omega
  have : NeZero a := ⟨a_pos.ne'⟩
  have five := five_le_card_word hb
  -- Step 7. The patches have radius `r` and overlaps `4 ^ (n + 1)`, and each is near at most `Δ` patches.
  obtain ⟨ε, ε_pos, level⟩ := exists_truncation_level hw
  have decay := (tendsto_pow_mul_tower (B := (a : ℝ) ^ 32) (z := (√2)⁻¹) (by positivity) (by positivity)
    (inv_lt_one_of_one_lt₀ Real.one_lt_sqrt_two)).const_mul (64 * (κ * a + 3) * a ^ 40 : ℝ)
  rw [mul_zero] at decay
  obtain ⟨n, negligible, two_le⟩ := ((decay.eventually (gt_mem_nhds ε_pos)).and (eventually_ge_atTop 2)).exists
  let r := 4 * (n + 1) + 1
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = (a ^ 2) ^ (2 * r) := ⟨_, rfl⟩
  have Δ_pos : 0 < Δ := by rw [hΔ]; positivity
  let η : ℝ := 64 * (√2)⁻¹ ^ 4 ^ n
  have η_pos : 0 < η := by positivity
  obtain ⟨τ, τ_pos, τ_lt, large⟩ := level Δ ((κ * a + 3) * Δ) (Δ * η) (ballFactor (Fintype.card (Word b)) a r)
    (by positivity) (by positivity) (le_trans (le_of_eq (by simp only [hΔ, η, r]; push_cast; ring)) negligible.le)
    ballFactor_pos (localFactor_lt_one _)
  refine ⟨τ, τ_pos, τ_lt, ?_⟩
  filter_upwards [large, eventually_gt_atTop (Γ * (2 * (a ^ 2) ^ (n + 1)))] with m ⟨x, j, hx, total, error⟩ room
  intro Pos _ _ H sparse expands layers keys E _ _ ρ f
  have few : (κ * a + 2) * (m / ((κ * a + 3) * Δ) * Δ) < m := by
    have fits := Nat.div_mul_le_self m ((κ * a + 3) * Δ)
    rw [mul_left_comm] at fits
    generalize m / ((κ * a + 3) * Δ) * Δ = faults at fits ⊢
    rcases faults.eq_zero_or_pos with rfl | pos
    · omega
    · linarith
  -- Step 1. Cover the block with patches.
  obtain ⟨P⟩ := exists_patches sparse ha room.le
  -- Step 5. By the bound on the cosine of overlapping sets, mixing a patch is gentle.
  have merge : OverlapsMerge ρ (4 ^ (n + 1)) η := fun I I' v overlap =>
    overlapping_sets (by omega) (le_trans (by norm_num) (Nat.pow_le_pow_right four_pos two_le)) (by omega) ρ
  have gentle := P.gentle five merge η_pos.le hΔ
  -- Steps 2 to 4. Visit all patches.
  obtain ⟨g, near, charged⟩ := keys.visit five P gentle hx j f Δ univ fun c _ => by
    rw [univ_inter, hΔ]
    exact card_ball_le
  -- Step 6. Discard the terms with many faults. The others are mixed on a giant set.
  have terms := (charged.decomposes (m / ((κ * a + 3) * Δ))).imp_good
    (P.mostlyMixed five (le_trans (by omega) (Nat.le_mul_of_pos_left a hD)) expands few)
  rw [card_univ, Fintype.card_fin] at terms
  refine (terms.of_near near).weaken (mul_le_mul_of_nonneg_right total (norm_nonneg f)) ?_
  rw [← mul_assoc, mul_div_right_comm, ← add_mul]
  exact mul_le_mul_of_nonneg_right error (norm_nonneg f)

end OptimalRounds.Sparse
