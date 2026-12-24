import ThresholdCircuits.Expansions.Counters

/-!
# Being near a span, modulo the integers

At a constant ratio of precision to width, we can do without counters. We say only that every real multiple of a tensor
is close to a combination of a few networks plus an integer tensor. This notion composes at once, and it follows from
an expansion. It takes the place of the paper's schemes with linear precision.
-/

noncomputable section

namespace ThresholdCircuits

open Finset Counters

variable {Ω Ω' O : Type} {δ δ' : ℝ} {T : Ω → ℤ} {c c' : ℕ} {Q Q' : (Ω → ℤ) → Prop}

theorem inv_two_pow_le {a b : ℕ} (h : a ≤ b) : ((2 : ℝ) ^ b)⁻¹ ≤ (2 ^ a)⁻¹ :=
  inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two h)

theorem mul_inv_pow_le {x : ℝ} {a b c : ℕ} (hx : x ≤ 2 ^ a) (h : a + b ≤ c) : x * (2 ^ c)⁻¹ ≤ (2 ^ b)⁻¹ := by
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact (mul_le_mul_of_nonneg_right hx (by positivity)).trans ((pow_add ..).ge.trans (pow_le_pow_right₀ one_le_two h))

/-- Modulo 1, every real multiple of `T` is within `δ` of the span of `count` functions with the property `Q`. -/
def Near (δ : ℝ) (T : Ω → ℤ) (count : ℕ) (Q : (Ω → ℤ) → Prop) : Prop :=
  ∃ (O : Type) (_ : Fintype O) (G : O → Ω → ℤ), Fintype.card O ≤ count ∧ (∀ o, Q (G o)) ∧
    ∀ r : ℝ, ∃ (a : O → ℝ) (z : Ω → ℤ), ∀ ω, |r * T ω - ∑ o, a o * G o ω - z ω| ≤ δ

namespace Near

theorem mono (h : Near δ T c Q) (hδ : δ ≤ δ') (hc : c ≤ c') (hQ : ∀ G, Q G → Q' G) : Near δ' T c' Q' :=
  let ⟨O, _, G, card, q, h⟩ := h
  ⟨O, _, G, card.trans hc, fun o => hQ _ (q o), fun r => let ⟨a, z, h⟩ := h r; ⟨a, z, fun ω => (h ω).trans hδ⟩⟩

/-- Functions whose coefficient is always zero need not have the property. -/
theorem of_family [Fintype O] (G : O → Ω → ℤ)
    (h : ∀ r : ℝ, ∃ a : O → ℝ, (∀ o, a o ≠ 0 → Q (G o)) ∧ ∀ ω, ∃ z : ℤ, |r * T ω - ∑ o, a o * G o ω - z| ≤ δ) :
    Near δ T (Fintype.card O) Q := by
  classical
  refine ⟨{o // Q (G o)}, inferInstance, (G ·), Fintype.card_subtype_le _, (·.2), fun r => ?_⟩
  choose a support z h using h r
  refine ⟨(a ·), z, fun ω => ?_⟩
  rw [Fintype.sum_of_injective Subtype.val Subtype.val_injective _ (fun o => a o * G o ω)
    (fun o ho => mul_eq_zero_of_left (not_imp_comm.1 (support o) fun q => ho ⟨⟨o, q⟩, rfl⟩) _) fun _ => rfl]
  exact h ω

/-- An exact identity has no error. -/
theorem of_eq [Fintype O] {G : O → Ω → ℤ} (a : O → ℤ) (e : ∀ ω, T ω = ∑ o, a o * G o ω) (hQ : ∀ o, Q (G o)) :
    Near 0 T (Fintype.card O) Q :=
  ⟨O, _, G, le_rfl, hQ, fun r => ⟨(r * a ·), 0, fun ω => by simp [e, mul_sum, mul_assoc]⟩⟩

/-- **Composition.** The coefficients do not magnify the second error, since it is the same for all multiples. -/
theorem trans (h : Near δ T c Q) (h' : ∀ G, Q G → Near δ' G c' Q') (hδ : 0 ≤ δ') : Near (δ + c * δ') T (c * c') Q' := by
  obtain ⟨O, _, G, card, q, h⟩ := h
  choose O' _ G' card' q' h' using fun o => h' _ (q o)
  refine ⟨Σ o, O' o, inferInstance, fun o => G' o.1 o.2, ?_, fun o => q' o.1 o.2, fun r => ?_⟩
  · rw [Fintype.card_sigma]
    exact (sum_le_sum fun o _ => card' o).trans (by simpa using Nat.mul_le_mul_right c' card)
  obtain ⟨a, z, h⟩ := h r
  choose a' z' h' using fun o => h' o (a o)
  refine ⟨fun o => a' o.1 o.2, fun ω => z ω + ∑ o, z' o ω, fun ω => ?_⟩
  have second : |∑ o, (a o * G o ω - ∑ o', a' o o' * G' o o' ω - z' o ω)| ≤ c * δ' :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun o _ => h' o ω).trans
      (by simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.2 card) hδ))
  refine le_of_eq_of_le (congrArg _ ?_) ((abs_add_le ..).trans (add_le_add (h ω) second))
  simp only [Fintype.sum_sigma, sum_sub_distrib, Int.cast_add, Int.cast_sum]
  ring

/-- Composition costs `N` bits of precision if there are fewer than `2 ^ N` functions. -/
theorem trans_of_few {K N : ℕ} (h : Near (2 ^ ((K + 1) * N))⁻¹ T c Q)
    (h' : ∀ G, Q G → Near (2 ^ ((K + 1) * N))⁻¹ G c' Q') (few : 1 + c ≤ 2 ^ N) :
    Near (2 ^ (K * N))⁻¹ T (c * c') Q' := by
  refine (h.trans h' (by positivity)).mono ?_ le_rfl fun _ => id
  rw [← one_add_mul]
  exact mul_inv_pow_le (a := N) (mod_cast few) (le_of_eq (by ring))

theorem comp {Q' : (Ω' → ℤ) → Prop} (h : Near δ T c Q) (φ : Ω' → Ω) (hQ : ∀ G, Q G → Q' fun ω => G (φ ω)) :
    Near δ (fun ω => T (φ ω)) c Q' :=
  let ⟨O, _, _, card, q, h⟩ := h
  ⟨O, _, _, card, fun o => hQ _ (q o), fun r => let ⟨a, _, h⟩ := h r; ⟨a, _, fun ω => h (φ ω)⟩⟩

/-- **Substitution** into a network `F` with integer entries, which magnifies the error. -/
theorem linear [Fintype Ω] {Q' : (Ω' → ℤ) → Prop} (h : Near δ T c Q) (F : Ω' → Ω → ℤ)
    (hF : ∀ x, ∑ ω, |(F x ω : ℝ)| * δ ≤ δ') (hQ : ∀ G, Q G → Q' fun x => ∑ ω, F x ω * G ω) :
    Near δ' (fun x => ∑ ω, F x ω * T ω) c Q' := by
  obtain ⟨O, _, G, card, q, h⟩ := h
  refine ⟨O, _, _, card, fun o => hQ _ (q o), fun r => ?_⟩
  obtain ⟨a, z, h⟩ := h r
  refine ⟨a, fun x => ∑ ω, F x ω * z ω, fun x => ?_⟩
  have error : |∑ ω, F x ω * (r * T ω - ∑ o, a o * G o ω - z ω)| ≤ δ' := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun ω _ => ?_).trans (hF x))
    exact (abs_mul ..).trans_le (mul_le_mul_of_nonneg_left (h ω) (abs_nonneg _))
  refine le_of_eq_of_le (congrArg _ ?_) error
  push_cast
  simp only [mul_sub, sum_sub_distrib, mul_sum, mul_left_comm (F x _ : ℝ)]
  rw [sum_comm (s := (univ : Finset O))]

end Near

/-! ## From an expansion -/

/-- What is left of the multiplier `ρ` before round `r`, when the integer parts and the heavy terms are dropped. -/
def residue (P : ℤ) (ρ : ℝ) (κ : Counters) : ℕ → ℝ
  | 0 => ρ
  | r + 1 =>
    if κ r .weight ≤ P then Int.fract (residue P ρ κ r * 2 ^ κ r .place) * 2 ^ (κ r .exponent - κ r .place) else 0

theorem residue_congr {P ρ r} {κ κ' : Counters} (h : ∀ i < r, κ i = κ' i) : residue P ρ κ r = residue P ρ κ' r := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [residue, h r r.lt_succ_self, ih fun i hi => h i (by omega)]

theorem weight_le_of_residue {P ρ r} {κ : Counters} (h : residue P ρ κ r ≠ 0) : ∀ i < r, κ i .weight ≤ P := by
  induction r with
  | zero => simp
  | succ r ih => exact Nat.forall_lt_succ_right.2 ⟨ih fun e => h (by simp [residue, e]), (ite_ne_right_iff.1 h).1⟩

/-- Modulo 1, each round changes `ρ a` by at most `2 ^ (-P)`. The digits are integers, so only the fractional parts of
their multipliers matter, and then the heavy terms are small. -/
theorem Expands.near [Fintype O] {n : ℕ} {a : ℤ} {κ : O → Counters} {val : O → ℤ} (h : Expands n a κ val 1) (P : ℕ)
    (ρ : ℝ) (r : ℕ) (hr : r ≤ n) :
    ∃ z : ℤ, |ρ * a - ∑ o, residue P ρ (κ o) r * (2 ^ exponent r n (κ o) * val o) - z| ≤ r * (2 ^ P)⁻¹ := by
  induction r with
  | zero => exact ⟨0, by simp [residue, ← mul_sum, h.sum_eq]⟩
  | succ r ih =>
    obtain ⟨z, hz⟩ := ih (by omega)
    obtain ⟨z', hz'⟩ := h.integral r hr (fun k => ⌊residue P ρ k r * 2 ^ k r .place⌋) fun k k' h₁ h₂ => by
      simp only [residue_congr h₁, h₂ .place (by simp)]
    let tiny (k : Counters) := if k r .weight ≤ P then 0 else Int.fract (residue P ρ k r * 2 ^ k r .place)
    have known : KnownAt r [.place, .weight] tiny := fun k k' h₁ h₂ => by
      simp only [tiny, residue_congr h₁, h₂ .place (by simp), h₂ .weight (by simp)]
    have small := h.small r hr tiny known (2 ^ P)⁻¹ fun k => by
      simp only [tiny]
      split_ifs with hk
      · rw [abs_zero]; positivity
      · rw [abs_of_nonneg (Int.fract_nonneg _)]
        refine (Int.fract_lt_one _).le.trans ((le_inv_mul_iff₀ (by positivity)).2 ?_)
        simpa using zpow_le_zpow_right₀ (one_le_two (α := ℝ)) (not_le.1 hk).le
    have split : ∑ o, residue P ρ (κ o) r * (2 ^ exponent r n (κ o) * val o) =
        ∑ o, residue P ρ (κ o) (r + 1) * (2 ^ exponent (r + 1) n (κ o) * val o) + z' + digitSum n r κ val tiny := by
      simp only [← hz', digitSum, ← sum_add_distrib]
      refine sum_congr rfl fun o _ => ?_
      have : exponent r n (κ o) = κ o r .exponent + exponent (r + 1) n (κ o) := by
        have : exponent 0 (r + 1) (κ o) = exponent 0 r (κ o) + κ o r .exponent := by simp [exponent, sum_range_succ]
        linarith [exponent_split (κ := κ o) hr, exponent_split (κ := κ o) (show r ≤ n by omega)]
      simp only [residue, tiny, this, zpow_add₀ (two_ne_zero (α := ℝ)), zpow_sub₀ (two_ne_zero (α := ℝ)), Int.fract]
      generalize ⌊residue P ρ (κ o) r * 2 ^ κ o r .place⌋ = m
      split_ifs <;> field_simp <;> ring
    refine ⟨z + z', ?_⟩
    rw [abs_le] at hz small ⊢
    push_cast
    constructor <;> linarith [hz.1, hz.2, small.1, small.2]

/-- A function is near the span of the terms of its expansion that are light in every round. -/
theorem ExpandsInto.near {n : ℕ} {Q : Counters → (Ω → ℤ) → Prop} (h : ExpandsInto n T 1 c Q) (P : ℕ) :
    Near (n * (2 ^ P)⁻¹) T c fun G => ∃ κ, Q κ G ∧ ∀ r < n, κ r .weight ≤ P := by
  obtain ⟨O, _, κ, G, card, h, q⟩ := h
  have none_left (k : Counters) : exponent n n k = 0 := sum_eq_zero fun i hi => ite_eq_right (not_le.2 (mem_range.1 hi))
  refine (Near.of_family G fun ρ => ?_).mono le_rfl card fun _ => id
  refine ⟨fun o => residue P ρ (κ o) n, fun o ne => ⟨_, q o, weight_le_of_residue ne⟩, fun ω => ?_⟩
  simpa only [none_left, zpow_zero, one_mul] using (h ω).near P ρ n le_rfl

end ThresholdCircuits
