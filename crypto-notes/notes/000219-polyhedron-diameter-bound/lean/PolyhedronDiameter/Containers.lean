import PolyhedronDiameter.PartitionFunction.MeanSize

/-!
# A complex that is not small has a dense set (Lemma 7.2)

Every face has a small subset, its fingerprint, that determines a container for the rest of it. On each container Φ is
nearly as large as it can be. If all containers were small, there would be few faces.
-/

noncomputable section
namespace PolyhedronDiameter
open Finset Real

/-- ℓ in equation (7.1). -/
def ℓ (ρ : ℝ) : ℝ := log (4 / ρ)

/-- The scale b of equation (7.1), at which density is measured. -/
def lowerScale (ρ h : ℝ) : ℝ := ρ ^ 2 * h / (32 * ℓ ρ)

variable {V : Type*} [Fintype V] [DecidableEq V] {K : Family V} {W : Finset V} {ρ h b δ : ℝ}

local notation "n" => (Fintype.card V : ℝ)

theorem one_le_ℓ (pos : 0 < ρ) (le : ρ ≤ 1) : 1 ≤ ℓ ρ :=
  calc 1 ≤ log (2 * 2) := by rw [log_mul two_ne_zero two_ne_zero]; linarith [log_two_gt_d9]
    _ ≤ ℓ ρ := log_le_log (by norm_num) ((le_div_iff₀ pos).2 (by linarith))

theorem lowerScale_pos (pos : 0 < ρ) (le : ρ ≤ 1) (hh : 0 < h) : 0 < lowerScale ρ h := by
  have := one_pos.trans_le (one_le_ℓ pos le)
  unfold lowerScale
  positivity

theorem lowerScale_le (pos : 0 < ρ) (le : ρ ≤ 1) (hh : 0 < h) : lowerScale ρ h ≤ h / 32 :=
  div_le_div₀ hh.le (mul_le_of_le_one_left hh.le (pow_le_one₀ pos.le le)) (by norm_num) (by linarith [one_le_ℓ pos le])

/-- `K` is *ρ-small inside `W` at scale `h`*. This is the substitute for a quota of `h * n` elements of `W` in a face. -/
def SmallInside (ρ h : ℝ) (K : Family V) (W : Finset V) : Prop := Φ K (weightOn W h) ≤ ρ * h * n

/-- **Definition 7.1.** `E` is *dense* for `K` if it is large, and Φ on it is nearly what it would be if all its subsets
were faces. -/
structure IsDense (ρ h : ℝ) (K : Family V) (E : Finset V) : Prop where
  large : ρ * n / 2 < #E
  full : (1 - ρ / 8) * lowerScale ρ h * #E ≤ Φ K (weightOn E (lowerScale ρ h))

/-- The elements whose links have nearly as many faces as `K` itself. The paper's Γ(T) is the container of the link
of `T`. -/
def container (δ b : ℝ) (W : Finset V) (K : Family V) : Finset V :=
  {x ∈ W | (1 - δ) * Z K (weightOn W b) < Z (link K {x}) (weightOn W b)}

/-- **Step 1.** Each element of the container lies in a random face with probability nearly `b`, so Φ is large on it. -/
theorem IsComplex.container_full (hK : IsComplex K) (hb : 0 ≤ b) :
    (1 - δ) * b * #(container δ b W K) ≤ Φ K (weightOn (container δ b W K) b) := by
  have mem {x} : x ∈ container δ b W K → _ := mem_filter.1
  generalize container δ b W K = Γ at mem ⊢
  have split : weightOn (W \ Γ) b + weightOn Γ b = weightOn W b := by
    ext x
    by_cases hx : x ∈ Γ
    · simp [weightOn_apply, hx, (mem hx).1]
    · simp [weightOn_apply, hx]
  have mean := hK.mean_part_le (weightOn_nonneg (W \ Γ) hb) (weightOn_nonneg Γ hb)
  rw [split] at mean
  refine le_of_mul_le_mul_left (le_trans ?_ mean) (hK.Z_pos (weightOn_nonneg W hb))
  calc Z K (weightOn W b) * ((1 - δ) * b * #Γ) = ∑ x, weightOn Γ b x * ((1 - δ) * Z K (weightOn W b)) := by
        rw [← sum_mul, sum_weightOn]; ring
    _ ≤ _ := sum_le_sum fun x _ => by
        by_cases hx : x ∈ Γ
        · exact mul_le_mul_of_nonneg_left (mem hx).2.le (weightOn_nonneg Γ hb x)
        · rw [weightOn_of_notMem hx, zero_mul, zero_mul]

/-- **Step 2.** Every face `I` has a fingerprint `T` of at most `b * n / δ` elements. -/
theorem IsComplex.exists_fingerprint (hK : IsComplex K) (hb : 0 ≤ b) {I : Finset V} (hI : I ∈ K) (inside : I ⊆ W) :
    ∃ T ⊆ I, δ * #T ≤ b * n ∧ I \ T ⊆ container δ b W (link K T) := by
  have hw := weightOn_nonneg W hb
  have start : Z K (weightOn W b) ≤ exp (b * n) := (Z_le_exp K hw).trans <| exp_le_exp.2 <|
    (sum_weightOn W b).trans_le (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (card_le_univ W)) hb)
  -- Take as many elements as possible while each lowers the number of faces in the link by a factor e^δ.
  obtain ⟨T, hT, largest⟩ := exists_max_image {T ∈ I.powerset | Z (link K T) (weightOn W b) ≤ exp (b * n - δ * #T)} card
    ⟨∅, by simpa using start⟩
  simp only [mem_filter, mem_powerset] at hT largest
  refine ⟨T, hT.1, ?_, fun x hx => ?_⟩
  · linarith [one_le_exp_iff.1 (((hK.link (hK.subset_mem hT.1 hI)).one_le_Z hw).trans hT.2)]
  obtain ⟨hxI, hxT⟩ := mem_sdiff.1 hx
  refine mem_filter.2 ⟨inside hxI, lt_of_not_ge fun falls => ?_⟩
  refine (largest (insert x T) ⟨insert_subset hxI hT.1, ?_⟩).not_gt (card_lt_card (ssubset_insert hxT))
  calc Z (link K (insert x T)) (weightOn W b) ≤ (1 - δ) * Z (link K T) (weightOn W b) := by
        rwa [link_link K (disjoint_singleton_left.2 hxT), ← insert_eq] at falls
    _ ≤ exp (-δ) * exp (b * n - δ * #T) :=
        mul_le_mul (by linarith [add_one_le_exp (-δ)]) hT.2 (Z_nonneg _ hw) (exp_pos _).le
    _ = _ := by rw [← exp_add, card_insert_of_notMem hxT]; push_cast; congr 1; ring

/-- Counting faces by their fingerprints, when all containers `Γ T` have at most `m` elements. -/
theorem Z_le_of_containers {𝒯 : Family V} {Γ : Finset V → Finset V} {m : ℝ} (hh : 0 ≤ h)
    (small : ∀ T ∈ 𝒯, (#(Γ T) : ℝ) ≤ m) (cover : ∀ I ∈ K, I ⊆ W → ∃ T ∈ 𝒯, T ⊆ I ∧ I \ T ⊆ Γ T) :
    Z K (weightOn W h) ≤ Z 𝒯 (fun _ => h) * exp (h * m) := by
  choose! print mem sub rest using cover
  rw [Z_weightOn, ← sum_fiberwise_of_maps_to (g := print) (t := 𝒯) fun I hI => mem I (mem_filter.1 hI).1 (mem_filter.1 hI).2,
    Z, sum_mul]
  refine sum_le_sum fun T hT => ?_
  obtain ⟨ℐ, e⟩ : ∃ ℐ, ℐ = {I ∈ {I ∈ K | I ⊆ W} | print I = T} := ⟨_, rfl⟩
  have shape (I) (hI : I ∈ ℐ) : T ⊆ I ∧ I \ T ⊆ Γ T := by
    simp only [e, mem_filter] at hI
    exact hI.2 ▸ ⟨sub I hI.1.1 hI.1.2, rest I hI.1.1 hI.1.2⟩
  rw [← e, prod_const]
  calc ∑ I ∈ ℐ, h ^ #I = h ^ #T * Z (link ℐ T) (weightOn (Γ T) h) := by
        rw [Z_weightOn, sum_filter, ← sum_link, filter_true_of_mem fun I hI => (shape I hI).1, mul_sum]
        refine sum_congr rfl fun I hI => ?_
        rw [ite_eq_left (shape I hI).2, ← pow_add, add_comm, card_sdiff_add_card_eq_card (shape I hI).1]
    _ ≤ h ^ #T * exp (h * m) := by
        refine mul_le_mul_of_nonneg_left ((Z_le_exp _ (weightOn_nonneg _ hh)).trans (exp_le_exp.2 ?_)) (pow_nonneg hh _)
        exact (sum_weightOn _ h).trans_le (mul_le_mul_of_nonneg_left (small T hT) hh)

/-- **Step 3.** If all containers are small, then so is `K`. -/
theorem IsComplex.smallInside_of_containers (hK : IsComplex K) (pos : 0 < ρ) (le : ρ ≤ 1) (hh : 0 < h)
    (small : ∀ T ∈ K, #(container (ρ / 8) (lowerScale ρ h) W (link K T)) ≤ ρ * n / 2) : SmallInside ρ h K W := by
  have hℓ := one_pos.trans_le (one_le_ℓ pos le)
  obtain ⟨k, hk⟩ : ∃ k, k = lowerScale ρ h * n / (ρ / 8) := ⟨_, rfl⟩
  refine (log_le_iff_le_exp (hK.Z_pos (weightOn_nonneg W hh.le))).2 ?_
  calc Z K (weightOn W h) ≤ Z {T ∈ K | (#T : ℝ) ≤ k} (fun _ => h) * exp (h * (ρ * n / 2)) := by
        refine Z_le_of_containers hh.le (fun T hT => small T (mem_filter.1 hT).1) fun I hI inside => ?_
        obtain ⟨T, sub, few, rest⟩ := hK.exists_fingerprint (δ := ρ / 8) (lowerScale_pos pos le hh).le hI inside
        exact ⟨T, mem_filter.2 ⟨hK.subset_mem sub hI, hk ▸ (le_div_iff₀' (by linarith)).2 few⟩, sub, rest⟩
    _ ≤ exp (k * log (1 / (ρ / 4)) + ρ / 4 * h * n) * exp (h * (ρ * n / 2)) :=
        mul_le_mul_of_nonneg_right (Z_le_of_rank (fun T hT => (mem_filter.1 hT).2) hh.le (by linarith) (by linarith))
          (exp_pos _).le
    _ = exp (ρ * h * n) := by
        rw [← exp_add, one_div_div, ← ℓ, hk, lowerScale]
        congr 1
        field_simp
        ring

/-- **Lemma 7.2, the container lemma.** -/
theorem IsComplex.exists_dense (hK : IsComplex K) (pos : 0 < ρ) (le : ρ ≤ 1) (hh : 0 < h)
    (large : ¬SmallInside ρ h K W) : ∃ E ⊆ W, IsDense ρ h K E := by
  obtain ⟨T, hT, large⟩ : ∃ T ∈ K, ρ * n / 2 < #(container (ρ / 8) (lowerScale ρ h) W (link K T)) := by
    by_contra! small
    exact large (hK.smallInside_of_containers pos le hh small)
  have hb := (lowerScale_pos pos le hh).le
  exact ⟨_, filter_subset _ _, large,
    ((hK.link hT).container_full hb).trans ((hK.link hT).Φ_mono (hK.link_subset T) (weightOn_nonneg _ hb))⟩

end PolyhedronDiameter
