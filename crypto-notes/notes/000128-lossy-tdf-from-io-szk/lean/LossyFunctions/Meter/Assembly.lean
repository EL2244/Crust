import LossyFunctions.Meter.Weights
import LossyFunctions.Meter.Ends
import LossyFunctions.Meter.Retry

/-!
# Putting the meter together
-/

noncomputable section
namespace LossyFunctions.Meter
open Complexity Cryptography Filter Function Regime

variable [Regime] [Attackers] [HasGenerator] {u w ℓ n m s : Scale} {γ : Index → ℝ} {Ω V : Index → Type}
  [∀ i, Bits (Ω i)] [∀ i, Coins (Ω i)] [∀ i, Fintype (Ω i)] [∀ i, Bits (V i)] [∀ i, Data (V i)] [∀ i, Fintype (V i)]
  [∀ i, DecidableEq (V i)] {e k : Index → ℕ} {G : ∀ i, (Output (V i) (e i) (len (Ω i)) → ℝ) → ℝ}
  {f : ∀ i, Str (k i) → Output (V i) (e i) (len (Ω i)) → Fin (m i) → Str (m i)}

/-- **The third layer.** Weighting the values and then applying the test is a meter. -/
theorem IsWeighting.isMeter (W : IsWeighting u ℓ n m γ G (fun i => busesOf (m i)) f) (he : FewClasses n m e)
    (uw : u ≪ w) (wn : w ≤ n) :
    IsMeter u w ℓ n γ fun i (C : Ω i → V i) => reading (G i) (f i) (preimages C) fun _ => 0 := by
  have nm := W.nm
  have samples {K : Index → Type} [∀ i, Bits (K i)] (C : ∀ i, K i → Ω i → V i) (hC : Small₂ m C) :
      Samples m fun i key => profile (e i) (len (Ω i)) (preimages (C i key)) fun _ => 0 :=
    samples_profile he.few C hC (fun _ => ∅) (Small.congr (f := fun _ _ => False) (by small) (by simp)) (fun _ _ => 0)
      (by simp)
  have value (i) (C : Ω i → V i) (y) :
      profile (e i) (len (Ω i)) (preimages C) (fun _ => 0) (.inl y) = (law C).mass y / (2 ^ e i * 2 ^ e i * 2) := by
    simp [profile, mass_eq_preimages, pow_add, div_div, mul_assoc]
  have label (i) (C : Ω i → V i) (l) : profile (e i) (len (Ω i)) (preimages C) (fun _ => 0) (.inr l) = 0 := by
    simp [profile]
  refine ⟨fun C hC => (W.estimable (samples C (by small))).mono nm.le, ?few, ?many, W.close he uw wn⟩
  case few =>
    rintro C hC ⟨S, hS, mem⟩
    refine W.few (S := fun i => (S i).image .inl) (samples (fun i _ => C i) (by small))
      (hS.of_le (.of_forall fun _ => Finset.card_image_le)) (mem.mono fun i mem o out => ?_)
    rcases o with y | l
    · rw [value, Law.mass_eq_zero fun h => out (by obtain ⟨ω, rfl⟩ := mem_support_law.1 h; simp [mem]), zero_div]
    · exact label ..
  case many =>
    refine fun {C} hC unlikely => W.many (M := fun i => 2 ^ e i * 2 ^ e i * 2) (uw.trans_le wn) (by small [he.short])
      (samples (fun i _ => C i) (by small)) (unlikely.mono fun i h o => ?_) (by small [he.few]) (.of_forall fun i => ?_)
    · rcases o with y | l
      · rw [value, ← pow_add, ← pow_succ]
        exact (div_le_self (Law.mass_nonneg _ _) (one_le_pow₀ one_le_two)).trans (h y)
      · rw [label]; positivity
    · simp only [Fintype.sum_sum_type, value, label, ← Finset.sum_div, Law.sum_mass, Finset.sum_const_zero, add_zero]
      push_cast
      rw [mul_one_div_cancel (by positivity)]

/-- **The meter exists,** given a test for tables whose values are long enough to hold the labels. -/
theorem exists_meter (uw : u ≪ w) (wℓ : w ≤ ℓ) (ℓn : ℓ ≪ n) (ns : n ≪ s) (hΩ : Short n Ω) (hV : Short n V)
    (test : ∀ (Y : Index → Type) [∀ i, Bits (Y i)] [∀ i, Data (Y i)],
      (∀* i, len (Y i) ≤ len (Ω i) + len (V i) + 2 * n i + 5) →
      ∃ Φ : ∀ i, (Bool × Str (n i) → Y i) → ℝ, IsTest u ℓ n s γ Φ) :
    ∃ Ψ : ∀ i, (Ω i → V i) → ℝ, IsMeter u w ℓ n γ Ψ := by
  obtain ⟨m, nm, ms⟩ := ns.exists_between
  obtain ⟨e, few, enough, short⟩ := (Poly.scale (le_refl m)).exists_digits
  replace short : ∀* i, e i ≤ n i + 1 := (m.le_T.and n.T_le).mono fun i h => short i _ (h.1.trans h.2)
  have he : Poly n e := .of_le (by small) short
  have hY : Short n fun i => Output (V i) (e i) (len (Ω i)) := by small
  -- The test of tables, the test of samplers, and the weights.
  obtain ⟨Φ, hΦ⟩ := test (fun i => Option (Output (V i) (e i) (len (Ω i)))) (short.mono fun i _ => by simp; omega)
  obtain ⟨G, hG⟩ := hΦ.exists_samplerTest (uw.le.trans wℓ) ℓn nm.le ms hY
  obtain ⟨k, f, hf⟩ := exists_prf (Y := fun i => Fin (m i) → Str (m i)) nm (hY.mono nm.le) (by small)
  have W : IsWeighting u ℓ n m γ G (fun i => busesOf (m i)) f :=
    ⟨nm, hG, small_busesOf (by small) (by small) (by small), fun i o => by cases o <;> simp [busesOf], hf⟩
  exact ⟨_, W.isMeter ⟨he, few, .of_forall enough⟩ uw (wℓ.trans ℓn.le)⟩

end LossyFunctions.Meter
