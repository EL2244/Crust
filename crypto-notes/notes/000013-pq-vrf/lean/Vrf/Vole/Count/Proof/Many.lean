import Vrf.Vole.Count.Proof.Writes
import Vrf.Vole.Count.Proof.Points
import Vrf.Vole.Count.Proof.Numbers
import Vrf.Vole.Statement.Claims
/-! # Many outputs, the bridge to opened seeds, and the listed sets -/
noncomputable section
namespace Vrf.Vole.Count
open Classical Common Qrom
open scoped ENNReal
variable {Ω Z α β : Type} {V : Z → Type}

/-- The planting for outputs that name several outputs of P. -/
def many (P : Planting Ω β) (see : α → List β) : Planting Ω α :=
  ⟨P.ι, P.weight, P.altered, fun w i y => ∃ v ∈ see y, P.outputs w i v⟩
theorem Serves.many {P : Planting Ω β} {τ tab win} {o : Z → Bool} {ε ε' : ℝ} (h : Serves (V := V) P τ tab win o ε ε')
    {see : α → List β} {m : ℕ} (hm : ∀ y, (see y).length ≤ m) :
    Serves (many P see) τ tab (fun w y => ∃ v ∈ see y, win w v) o ε (m * ε') := by
  refine ⟨fun w y ⟨v, hv, k⟩ => (h.1 w v k).trans (ENNReal.tsum_le_tsum fun c =>
    mul_le_mul_right (ind_mono fun e => ⟨e.1, v, hv, e.2⟩) _), h.2.1, h.2.2.1, fun w y => ?_⟩
  have (l : List β) : ∑' i, P.weight w i * ind (∃ v ∈ l, P.outputs w i v) ≤ l.length * .ofReal ε' := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]
      refine le_trans ?_ (add_le_add (h.2.2.2 w a) ih)
      simp only [Planting.heap, ← ENNReal.tsum_add, ← mul_add, List.exists_mem_cons_iff]
      exact ENNReal.tsum_le_tsum fun i => mul_le_mul_right (ind_or_le ..) _
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast]
  exact (this _).trans (mul_le_mul_left (Nat.cast_le.2 (hm y)) _)
theorem bridge : Bridge := by
  refine fun S R X T e C sa co g σ π s hs => ⟨Finset.card_image_le.trans ((Finset.card_le_univ _).trans_eq (by simp)), ?_, ?_⟩
  · rintro ⟨s', h, i, j, hj, t, ht, e⟩
    obtain rfl : s' = s := Option.some.inj (h.symm.trans hs)
    exact ⟨(σ, ⟨i, j⟩, s' i j), Finset.mem_image.2 ⟨⟨i, j⟩, by simpa using hj, rfl⟩, t, ht, e⟩
  · rintro ⟨_, h, t, ht, e⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
    exact ⟨s, hs, x.1, x.2, by simpa using hx, t, ht, e⟩
theorem cap_iff_margin {L C x : ℝ} : Cap L C x ↔ Margin L C x := by
  rw [Cap, Margin, chernoff, ← Real.rpow_intCast]; norm_num
/-- Some x meets the condition of Lemma 2. -/
theorem exists_cap (d : ℕ) {C : ℝ} (hC : 0 < C) : ∃ x, Cap (2 ^ d) C x := by
  have h0 : (0 : ℝ) < 2 ^ d * 2 ^ 127 / C := by positivity
  unfold Cap chernoff
  generalize (2 : ℝ) ^ d * 2 ^ 127 / C = μ at h0
  have k : (0 : ℝ) < (268 + (d + 1) : ℕ) := by positivity
  refine ⟨6 * μ + (268 + (d + 1) : ℕ), by linarith, ?_⟩
  calc _ ≤ 1 * (1 / 2 : ℝ) ^ (6 * μ + (268 + (d + 1) : ℕ)) := by
        refine mul_le_mul (Real.exp_le_one_iff.2 (by linarith)) (Real.rpow_le_rpow (by positivity) ?_ (by positivity))
          (by positivity) zero_le_one
        rw [div_le_iff₀ (by linarith)]; nlinarith [Real.exp_one_lt_three]
    _ ≤ (1 / 2 : ℝ) ^ ((268 + (d + 1) : ℕ) : ℝ) :=
        (one_mul _).trans_le (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith))
    _ = _ := by rw [Real.rpow_natCast, zpow_neg, zpow_ofNat, one_div_pow, pow_add, pow_succ' _ d, inv_eq_one_div, div_div]
theorem atSets : AtSets := by
  intro y hy G Head Tail Pad Com _ _ _ _ _ hτ hC hn x
  obtain ⟨τ, b, c⟩ := y
  obtain ⟨k₁, -, k₂⟩ : 17 ≤ c ∧ _ ∧ b / τ ≤ 22 := sets_small.2 _ hy
  obtain rfl : G.τ = τ := hτ
  have d (i) : G.n i + 1 = depth G.τ b i := hn i
  refine ⟨hC ▸ Nat.pow_le_pow_right two_pos (by dsimp only; omega), (numbers.1 _ hy).1, fun i => ⟨?_, ?_⟩,
    fun dm ln z R C sa co g σ F k t h => (Nat.cast_le (α := ℝ)).1 ((fewPoints G _ _ _ _ _ _ z R C sa co g σ F x k t h).trans_eq ?_)⟩
  · have := hn i; dsimp only at this; split_ifs at this <;> omega
  · simp only [x, d, hC, Nat.cast_pow]; exact (numbers.1 _ hy).2.1 i
  · simp only [points, x, d]; push_cast; rfl
end Vrf.Vole.Count
