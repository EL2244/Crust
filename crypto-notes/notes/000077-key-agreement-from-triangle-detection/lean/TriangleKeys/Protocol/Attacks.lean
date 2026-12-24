import TriangleKeys.Protocol.Inverters

/-!
# Two attacks (Section 5)

Eve computes the values of some indices, and looks among them for the one that Bob points to. If she tries all the indices,
she learns the key. If she tries only `m` of them, as Bob does, her advantage is still about `m / 2L`.
-/

noncomputable section
namespace TriangleKeys
open Filter Finset Function
set_option synthInstance.maxSize 1024

section
variable {ℓ : ℕ} {J Tables : Type} [Fintype J] [Finite Tables] [Nonempty Tables] (sum : Tables → Str ℓ → 𝕂 ℓ)

open Classical in
/-- The index with the value `v` among those that were tried, provided that there is exactly one. -/
def lookUp (tried : J → Str ℓ) (values : J → 𝕂 ℓ) (v : 𝕂 ℓ) : Str ℓ := ∑ j, if values j = v then tried j else 0

/-- An inverter that tries a fraction of the indices succeeds with about that probability. -/
theorem le_inversion_lookUp {tried : J → Str ℓ} (distinct : Injective tried) :
    Fintype.card J / 2 ^ ℓ - slack ℓ ≤
      inversion sum fun p => .pure (lookUp tried (fun j => value sum p.1 (tried j)) p.2) := by
  classical
  have among : (unif (Str ℓ)).pr (· ∈ univ.image tried) = Fintype.card J / 2 ^ ℓ := by
    rw [pr_unif_mem, card_image_of_injective _ distinct]
    simp
  have coincide := pr_values_coincide_le_slack sum
  rw [← pr_unif_fst (Ξ := Str ℓ)] at coincide
  simp only [inversion, Law.pr_pure, ← Law.pr_eq]
  rw [← among, ← pr_unif_snd (Ξ := Instance Tables ℓ), sub_le_iff_le_add]
  refine (Law.pr_le_add _ fun (I, i) mem => or_iff_not_imp_right.2 fun values => ?_).trans (add_le_add le_rfl coincide)
  obtain ⟨j, -, rfl⟩ := mem_image.1 mem
  simp [lookUp, (not_not.1 values).eq_iff, distinct.eq_iff]

end

variable {m : Model} {sizes : Sizes} {ℓ : ℕ → ℕ} {Tables : ℕ → Type} [∀ n, Written (Tables n)] [∀ n, Finite (Tables n)]
  [∀ n, Nonempty (Tables n)] {sum : ∀ n, Tables n → Str (ℓ n) → 𝕂 (ℓ n)} {ν c w β : ℝ}

/-- Whoever can compute all the sums learns the key. -/
theorem Computes.exists_eve [Width ℓ c] (h : Computes m w sum) (large : Large fun n => 2 ^ ℓ n)
    (le : c ≤ w := by exponents) : ∃ eve : ∀ n, Transcript (Tables n) (ℓ n) → Law F2,
      HasExponent m w eve ∧ Negligible fun n => 1 / 2 - (merkle (sum n)).advantage (eve n) := by
  have := h.samples.input
  have sums := h.call (a := w) fun n (p : Instance (Tables n) (ℓ n) × 𝕂 (ℓ n)) => p.1.1
  have inverter : Computes m w fun n (p : Instance (Tables n) (ℓ n) × 𝕂 (ℓ n)) => lookUp id (value (sum n) p.1) p.2 :=
    sums.step fun _ p sums => lookUp id (fun i => p.1.2 i + sums i) p.2
  obtain ⟨eve, δ, cost, small, gains⟩ := inverter.samples.exists_eve sum large
  refine ⟨eve, cost, (small.add (negligible_slack large)).of_le (gains.mono fun n gains => ?_)⟩
  have succeeds := (le_inversion_lookUp (sum n) injective_id).trans gains
  rw [show (Fintype.card (Str (ℓ n)) : ℝ) / 2 ^ ℓ n = 1 by simp] at succeeds
  have atMost : (merkle (sum n)).advantage (eve n) ≤ 1 - 1 / 2 :=
    sub_le_sub_right (Law.ex_le_const _ fun _ => Law.pr_le_one ..) _
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- So the protocol withstands no cost beyond that of all the sums. -/
theorem Computes.not_withstands [Width ℓ c] (h : Computes m w sum) (large : Large fun n => 2 ^ ℓ n) (lt : w < β)
    (le : c ≤ w := by exponents) : ¬Withstands m sizes (fun n => merkle (sum n)) β := by
  rintro ⟨ξ, pos, secure⟩
  obtain ⟨eve, cost, small⟩ := h.exists_eve large le
  have tiny : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-ξ) + 1 / (n : ℝ) ^ 1 ≤ 1 / 2 := by clear * - pos; growth
  obtain ⟨n, bound, small, tiny⟩ :=
    ((secure eve (cost.hasCost lt)).frequently.and_eventually ((small.abs_le_inv_pow 1).and tiny)).exists
  linarith [(abs_le.1 small).2, (abs_lt.1 bound).2]

/-- An eavesdropper that imitates Bob has an advantage that is not negligible. -/
theorem Evaluates.exists_eve (h : Evaluates m sum ν) : ∃ eve : ∀ n, Transcript (Tables n) (ℓ n) → Law F2,
    HasExponent m ν eve ∧ ∀ᶠ n in atTop, 2 / √(2 ^ ℓ n) ≤ (merkle (sum n)).advantage (eve n) := by
  have ⟨indices, large, _, _⟩ := h
  let Challenge (n) := Instance (Tables n) (ℓ n) × 𝕂 (ℓ n)
  have drawn : Samples m ν fun n (_ : Challenge n) => distinctIndices (ℓ n) := .distinctIndices large
  have values := h.values.call (a := ν) fun n (p : Challenge n × (Place (ℓ n) → Str (ℓ n))) => (p.1.1, p.2)
  have inverter := drawn.map (g := fun n p tried => lookUp tried (fun j => value (sum n) p.1 (tried j)) p.2)
    (values.step fun _ p values => lookUp p.2 values p.1.2)
  obtain ⟨eve, δ, cost, small, gains⟩ := inverter.exists_eve sum large
  obtain ⟨k, polynomial⟩ := Shared.polyBounded_iff_eventually.1 indices.count.polyBounded
  refine ⟨eve, cost, ?_⟩
  filter_upwards [gains, (small.add (negligible_slack large)).abs_le_inv_pow k, polynomial,
    large.tendsto_bits.eventually (eventually_ge_atTop 5)] with n gains small polynomial five
  have succeeds : listLength (ℓ n) / 2 ^ ℓ n - slack (ℓ n) ≤ 2 * (merkle (sum n)).advantage (eve n) + δ n := by
    refine (Law.const_le_ex_support (distinctIndices (ℓ n)) fun tried mem => ?_).trans ((Law.ex_comm ..).trans_le gains)
    have := le_inversion_lookUp (sum n) (injective_of_mem_distinctIndices (by omega) mem)
    rwa [Fintype.card_fin] at this
  -- Now `m / L` is at least `5 / √L`, and the negligible terms are below `1 / √L`.
  have one : (1 : ℝ) ≤ √(2 ^ ℓ n) := Real.one_le_sqrt.2 (one_le_pow₀ one_le_two)
  have square : √(2 ^ ℓ n) * √(2 ^ ℓ n) = (2 : ℝ) ^ ℓ n := Real.mul_self_sqrt (by positivity)
  have many : 5 / √(2 ^ ℓ n) ≤ listLength (ℓ n) / 2 ^ ℓ n := calc
    _ = √(2 ^ ℓ n) * 5 / 2 ^ ℓ n := by rw [← mul_div_mul_left 5 _ (zero_lt_one.trans_le one).ne', square]
    _ ≤ √(2 ^ ℓ n) * ℓ n / 2 ^ ℓ n := by gcongr; exact_mod_cast five
    _ ≤ _ := by gcongr; exact le_listLength
  have few : 1 / (n : ℝ) ^ k ≤ 1 / √(2 ^ ℓ n) := one_div_le_one_div_of_le (by positivity) <|
    (le_mul_of_one_le_left (Real.sqrt_nonneg _) one).trans (square.trans_le (by exact_mod_cast polynomial))
  simp only [div_eq_mul_inv _ √_] at many few ⊢
  linarith [(abs_le.1 small).2]

end TriangleKeys
