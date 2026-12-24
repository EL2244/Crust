import BeyondAlekhnovich.UniformFactor.Pads

/-!
# Making one factor of the noise uniform (Lemma 12.3)

A shortened family is a gate pad, and after absorbing it is an input pad whose short factor is uniform. Garbling gives
noise, with a uniform short factor, that is independent of the public list. Stacking many samples turns that list into
thin noise.

So one pass both removes the term `Z(ψ)` and makes the factor uniform. Each pad has its own list `A`, which costs only a
fixed power of `n` in the total width of the list.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Cryptography Filter Shared
set_option synthInstance.maxSize 2000

section
variable {I J X R C : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype R] [Fintype C]

theorem ShortNoise.uniformlyShortened {K : Type} [Fintype K] {ρ t total r ε ε' : ℝ}
    {ν : Law (I → Fam J (X × R) C)} (h : ShortNoise ρ t r ε ν) (sizes : t ≤ total ∧ r ≤ Fintype.card K ∧ ε ≤ ε') :
    RandomCoset ν (UniformlyShortened K ρ total ε') := by
  refine RandomCoset.mono h ?_
  rintro _ F ⟨thin, 𝒜, ℒ, list, short, rfl⟩
  obtain ⟨L, rfl⟩ := short.exists_eq K sizes.2.1
  exact ⟨thin.mono sizes.2.2, 𝒜, L, list.mono le_rfl sizes.1, fun _ => mem_tuplesIn⟩

end

/-- The public list of a gate pad consists of `Z` and of each entry of `A` in each place `i`. -/
protected theorem LooksUniformGiven.spread {ζ I κ : ℕ → Type} [∀ n, Fintype (ζ n)] [PolyCard ζ] [∀ n, Fintype (I n)]
    [∀ n, DecidableEq (I n)] [PolyCard I] [∀ n, Fintype (κ n)] [PolyCard κ]
    {U : ℕ → Type} [∀ n, AddCommGroup (U n)] [∀ n, Module F2 (U n)] [∀ n, Bits (U n)] [∀ n, Finite (U n)] [hU : PolySpace U]
    {μ : ∀ n, Law (((ζ n → I n → U n) × (κ n → U n)) × (I n → U n))} (h : LooksUniformGiven μ) :
    LooksUniformGiven fun n => (μ n).map fun y => (Sum.elim y.1.1 (spread (I n) y.1.2), y.2) :=
  have := hU.linear
  (h.transform (Y := fun n => ζ n ⊕ I n × κ n → I n → U n) (W := fun n => I n → U n)
    (fun n π => Sum.elim π.1 (spread (I n) π.2)) (fun _ _ => 0) (fun _ => .id)
    (fun _ => degLE_of_affine (affine_sumElim IsAffine.id.fst (isAffine_spread IsAffine.id.snd))) (fun _ => .const 0)
    (.of_forall fun _ => Function.surjective_id)).of_eq fun n => by simp only [LinearMap.id_apply, add_zero]

/-- The three sizes after `N ^ z` samples are stacked, each with the noise of `N ^ σ` input pads and of `g` gates. -/
private theorem stacked_sizes {N g ρ : ℝ} {σ b θ z w u c k : ℕ} (hN : 2 ≤ N) (hg : 0 ≤ g) (hρ : 0 ≤ ρ)
    (count : N ^ σ + g ≤ N ^ b) (hw : z + b + θ + 2 ≤ w) (hk : k = z + u + σ + 2) :
    N ^ z * (g * N ^ c * ρ + N ^ σ * (N ^ c * ρ)) ≤ N ^ (z + b + c) * ρ ∧
    N ^ z * (N ^ σ * N ^ (u + 1) + g * (1 / N ^ w * N ^ (u + (σ + 3)))) ≤ N ^ k ∧
    1 / N ^ (θ + 1) + N ^ z * (N ^ σ * (1 / N ^ w) + g * (1 / N ^ w)) ≤ 1 / N ^ θ := by
  have pos : 0 < N := by linarith
  have ratio {a e f : ℕ} (h : a + f ≤ e + w) : N ^ a / N ^ w ≤ N ^ e / N ^ f := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by linarith) h
  have gates : g ≤ N ^ b := by linarith [pow_pos pos σ]
  refine ⟨?_, ?_, ?_⟩
  · calc _ = N ^ z * (N ^ σ + g) * N ^ c * ρ := by ring
      _ ≤ N ^ z * N ^ b * N ^ c * ρ := by gcongr
      _ = _ := by ring
  · calc _ ≤ N ^ z * (N ^ σ * N ^ (u + 1) + N ^ b * (1 / N ^ w * N ^ (u + (σ + 3)))) := by gcongr
      _ = N ^ (z + u + σ + 1) + N ^ (z + b + u + σ + 3) / N ^ w := by ring
      _ ≤ N ^ (z + u + σ + 1) + N ^ (z + u + σ + 1) / N ^ 0 := add_le_add le_rfl (ratio (by omega))
      _ = 2 * N ^ (z + u + σ + 1) := by ring
      _ ≤ N * N ^ (z + u + σ + 1) := by gcongr
      _ = _ := by rw [hk]; ring
  · calc _ = 1 / N ^ (θ + 1) + N ^ z * (N ^ σ + g) / N ^ w := by ring
      _ ≤ 1 / N ^ (θ + 1) + N ^ (z + b) / N ^ w := by rw [pow_add N z]; gcongr
      _ ≤ 1 / N ^ (θ + 1) + N ^ 0 / N ^ (θ + 1) := add_le_add le_rfl (ratio (by omega))
      _ = 2 / N ^ (θ + 1) := by ring
      _ ≤ N / N ^ (θ + 1) := by gcongr
      _ = _ := by rw [div_eq_div_iff (by positivity) (by positivity)]; ring

/-- **Lemma 12.3.** At the price of `z` more row digits, the term `Z(ψ)` can be removed and the short family `W` made
uniform. It is then shorter than the whole by a factor `n` only. -/
theorem uniform_factor (hard : Assumption) (θ : ℕ) : ∃ w z g : ℕ, 0 < z ∧ ∀ {h d x p m c x' k : ℕ} (I : Index h) (J : Index d)
    (X : Index x) (R : Index p) (C : Index m) (κ : Index c) (X' : Index x') (K : Index k) (ρ : ℕ → ℝ),
    (∀ n, 0 ≤ ρ n) → w ≤ d + x → x' = z + x → k + 1 = d + x' →
    (CanLookUniform fun n (π : (Fin n → I n → Fam (J n) (X n × R n) (C n)) × (κ n → Fam (J n) (X n × R n) (C n))) =>
      Shortened (ρ n) (1 / (n : ℝ) ^ w) π.1 π.2) →
    CosetCanLookUniform (V := fun n => I n → Fam (J n) (X' n × R n) (C n)) fun n =>
      UniformlyShortened (K n) (ρ n) ((n : ℝ) ^ (g + c) * ρ n) (1 / (n : ℝ) ^ θ) := by
  obtain ⟨σ, c₀, garble⟩ := garbling hard
  obtain ⟨a, inputs⟩ := exists_input_pad hard (σ + 3)
  -- Apart from the lists `A`, the garbled list has at most `n ^ b` entries.
  obtain ⟨b, count⟩ := polyBounded_iff_eventually.1
    (((PolyBounded.id.pow σ).add (PolyBounded.id.pow (a + c₀))).add ((PolyBounded.id.pow (a + c₀)).mul .id))
  obtain ⟨z, hz⟩ : ∃ z, z = b + (θ + 1) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = z + b + θ + σ + 7 := ⟨_, rfl⟩
  refine ⟨w, z, z + b, by omega, ?_⟩
  intro h d x p m c x' k I J X R C κ X' K ρ hρ tall hx' hk shortened
  obtain ⟨u, hu⟩ : ∃ u, d + x = u + (σ + 3) := ⟨d + x - (σ + 3), by omega⟩
  -- Steps 1 and 2: the pads.
  obtain ⟨noise, input, input_form⟩ := inputs (I := I) (J := J) (X := X) (R := R) (C := C) (κ := κ)
    (ε := fun n => 1 / (n : ℝ) ^ w) u (by omega) hu.le hρ (by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity), ← pow_add]
    exact pow_le_pow_right₀ (Nat.one_le_cast.2 hn) (by omega)) shortened
  obtain ⟨μ, looks, form⟩ := shortened
  have gate := LooksUniformGiven.spread (ζ := fun n => Fin n) (I := fun n => I n) (κ := fun n => κ n)
    (U := fun n => Fam (J n) (X n × R n) (C n)) looks
  -- Step 3: garbling.
  have hides := garble a (V := fun n => I n → Fam (J n) (X n × R n) (C n)) (κ := fun n => Fin n ⊕ I n × κ n)
    (V₁ := fun n => Shortened.Lefts (J n) (X n) (R n) (C n) (1 / (n : ℝ) ^ w))
    (V₂ := fun n => Shortened.Rights (I n) (J n) (X n) (R n) (C n) (1 / (n : ℝ) ^ w))
    (fun n => Shortened.product (I n) (J n) (X n) (R n) (C n) (1 / (n : ℝ) ^ w)) input gate
    (form.mono fun n form _ hy => by
      obtain ⟨y, mem, rfl⟩ := Law.mem_support_map.1 hy
      exact (form y mem).gate)
  -- Step 4: stacking.
  have e (n : ℕ) : X' n ≃ Fin (n ^ z) × X n := X'.equiv ((Index.digits z).prod X) hx' n
  refine ⟨_, hides.stack (Z := fun n => Fin (n ^ z)) (W := fun n => I n → Fam (J n) (X' n × R n) (C n))
    (fun n t => (place (J := J n) (R := R n) (C := C n) (e n) t).compLeft (I n)) fun n => place_onto (e n), ?_⟩
  filter_upwards [form, input_form, count, eventually_ge_atTop 2] with n form input_form count hn
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have count : (n : ℝ) ^ σ + (n : ℝ) ^ (a + c₀) + (n : ℝ) ^ (a + c₀) * n ≤ (n : ℝ) ^ b := by exact_mod_cast count
  refine (((ShortNoise.copies input_form _).add ((Shortened.product_noise (by positivity)).copies _)).stack (e n)
    (δ := 1 / (n : ℝ) ^ (θ + 1)) (fun G hG => ?_) (hρ n) (by positivity) (by positivity) ?_).uniformlyShortened ?_
  · rw [Law.map_map] at hG
    obtain ⟨y, hy, rfl⟩ := Law.mem_support_map.1 hG
    exact ⟨_, _, (form y hy).1, rfl⟩
  · simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_pow]
    rwa [hz, pow_add (n : ℝ) b, one_div_mul_eq_div, mul_div_cancel_right₀ _ (by positivity)]
  · simp only [Fintype.card_prod, Index.card, Fintype.card_fin, ← Nat.pow_add, hu, Nat.cast_pow, mul_zero, add_zero]
    exact stacked_sizes hN (by positivity) (hρ n) (le_trans (le_add_of_nonneg_right (by positivity)) count)
      (by omega) (by omega)

end BeyondAlekhnovich
