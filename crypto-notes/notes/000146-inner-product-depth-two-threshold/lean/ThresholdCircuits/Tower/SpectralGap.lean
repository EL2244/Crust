import ThresholdCircuits.Tower.Angles

/-!
# From angles to a Poincaré inequality

Take any number of actions of the field with 64 elements. Suppose that each commutes with all but three of the others,
and forms a Heisenberg group with each of those three. Then the Laplacian `Δ` satisfies `Δ² ≥ Δ / 2`, however many
actions there are.
-/

noncomputable section

namespace ThresholdCircuits.Tower

open Finset

variable {F Γ K : Type} [Field F] [Fintype F] [Fintype Γ] [Fintype K]

/-- Vectors that are nearly at right angles, or closer, cannot cancel. -/
theorem sum_dot_le (q : K → Γ → ℝ) (near : K → Finset K) (few : ∀ k, #(near k) ≤ 3)
    (h : ∀ k l, 0 ≤ q k ⬝ᵥ q l ∨ l ∈ near k ∧ k ∈ near l ∧ 0 ≤ 14 * (q k ⬝ᵥ q l) + q k ⬝ᵥ q k + q l ⬝ᵥ q l) :
    ∑ k, q k ⬝ᵥ q k ≤ 2 * ((∑ k, q k) ⬝ᵥ ∑ k, q k) := by
  classical
  have pos (k : K) := dot_self_nonneg (q k)
  let slack (k l : K) : ℝ := if l ∈ near k then q k ⬝ᵥ q k else 0
  have slack_pos (k l : K) : 0 ≤ slack k l := by dsimp only [slack]; split_ifs; exacts [pos k, le_rfl]
  have term (k l : K) : 0 ≤ 14 * (q k ⬝ᵥ q l) + slack k l + slack l k := by
    obtain h | ⟨hl, hk, h⟩ := h k l
    · linarith [slack_pos k l, slack_pos l k]
    · simpa only [slack, ite_eq_left hl, ite_eq_left hk] using h
  have h₁ : ∑ k, 14 * (q k ⬝ᵥ q k) ≤ ∑ k, ∑ l, (14 * (q k ⬝ᵥ q l) + slack k l + slack l k) :=
    sum_le_sum fun k _ => le_trans (by linarith [slack_pos k k]) (single_le_sum (fun l _ => term k l) (mem_univ k))
  have h₂ : ∑ k, ∑ l, slack k l ≤ ∑ k, 3 * (q k ⬝ᵥ q k) := sum_le_sum fun k _ => by
    simp only [slack, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast few k) (pos k)
  have h₃ : ∑ k, ∑ l, slack l k = ∑ k, ∑ l, slack k l := sum_comm
  simp only [sum_add_distrib, ← mul_sum] at h₁ h₂
  rw [sum_dotProduct]
  simp only [dotProduct_sum]
  linarith [sum_nonneg fun k (_ : k ∈ univ) => pos k]

/-- What is left of a function when its average over the action is subtracted. The Laplacian is the sum of these
projections. -/
def deviation (X : F → Γ → Γ) : (Γ → ℝ) →ₗ[ℝ] Γ → ℝ := .id - average X

omit [Field F] [Fintype Γ] in
theorem deviation_apply (X : F → Γ → Γ) (u : Γ → ℝ) : deviation X u = u - average X u := rfl

theorem IsAction.deviation_dot {X : F → Γ → Γ} (hX : IsAction X) (u g : Γ → ℝ) :
    deviation X u ⬝ᵥ g = deviation X u ⬝ᵥ deviation X g := by
  simp only [deviation_apply, sub_dotProduct, dotProduct_sub, hX.average_dot u (hX.invariant g), sub_self, sub_zero]

omit [Field F] in
/-- The deviation is controlled by the differences along the edges. -/
theorem deviation_le (hF : Fintype.card F = 64) (X : F → Γ → Γ) (g : Γ → ℝ) :
    64 * (deviation X g ⬝ᵥ deviation X g) ≤ ∑ a, ∑ v, (g v - g (X a v)) ^ 2 := by
  rw [sum_comm, dotProduct, mul_sum]
  refine sum_le_sum fun v _ => ?_
  have := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun a => g v - g (X a v))
  simp only [sum_sub_distrib, sum_const, card_univ, hF, nsmul_eq_mul, Nat.cast_ofNat] at this
  simp only [deviation_apply, Pi.sub_apply, average_apply, Fintype.expect_eq_sum_div_card, hF, Nat.cast_ofNat]
  linarith

/-- On a connected graph, every function is a Laplacian plus a constant. -/
theorem exists_laplacian_eq {X : K → F → Γ → Γ} (hX : ∀ k, IsAction (X k))
    (connected : ∀ f : Γ → ℝ, (∀ k, Invariant (X k) f) → ∀ a b, f a = f b) (f : Γ → ℝ) :
    ∃ (u : Γ → ℝ) (c : ℝ), ∀ v, f v = (∑ k, deviation (X k) u) v + c := by
  let total : (Γ → ℝ) →ₗ[ℝ] Γ → ℝ :=
    { toFun u _ := ∑ v, u v
      map_add' _ _ := funext fun _ => sum_add_distrib
      map_smul' _ _ := funext fun _ => (mul_sum _ _ _).symm }
  suffices kernel : ∀ u, (∑ k, deviation (X k) + total) u = 0 → u = 0 by
    obtain ⟨u, rfl⟩ := LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero _).2 kernel) f
    exact ⟨u, ∑ v, u v, fun v => by rw [LinearMap.add_apply, LinearMap.sum_apply]; rfl⟩
  intro u hu
  have squares : ∑ k, deviation (X k) u ⬝ᵥ deviation (X k) u + (∑ v, u v) ^ 2 = 0 := by
    have e : total u ⬝ᵥ u = (∑ v, u v) ^ 2 := by rw [sq, mul_sum]; rfl
    simpa only [LinearMap.add_apply, LinearMap.sum_apply, add_dotProduct, sum_dotProduct, zero_dotProduct, e,
      fun k => (hX k).deviation_dot u u] using congrArg (· ⬝ᵥ u) hu
  have nonneg (k) (_ : k ∈ univ) := dot_self_nonneg (deviation (X k) u)
  have constant := connected u fun k => by
    have : deviation (X k) u = 0 := dotProduct_self_eq_zero.1 <|
      le_antisymm (by linarith [single_le_sum nonneg (mem_univ k), sq_nonneg (∑ v, u v)]) (dot_self_nonneg _)
    rw [deviation_apply, sub_eq_zero] at this
    exact this ▸ (hX k).invariant u
  funext v
  have : Nonempty Γ := ⟨v⟩
  have : (∑ v, u v) ^ 2 = 0 := le_antisymm (by linarith [sum_nonneg nonneg]) (sq_nonneg _)
  simpa [sum_congr rfl fun w (_ : w ∈ univ) => constant w v] using this

/-- **The Poincaré inequality,** with a constant that does not depend on the number of actions. -/
theorem poincare_of_heisenberg (hF : Fintype.card F = 64) (X : K → F → Γ → Γ) (hX : ∀ k, IsAction (X k))
    (near : K → Finset K) (few : ∀ k, #(near k) ≤ 3)
    (pairs : ∀ k l, Commutes (X k) (X l) ∨ l ∈ near k ∧ k ∈ near l ∧ (Heisenberg (X k) (X l) ∨ Heisenberg (X l) (X k)))
    (connected : ∀ f : Γ → ℝ, (∀ k, Invariant (X k) f) → ∀ a b, f a = f b) :
    Poincare (fun g : K × F => X g.1 g.2) 1 := by
  intro f
  obtain ⟨u, c, hf⟩ := exists_laplacian_eq hX connected f
  -- The angles give `⟨Δ u, u⟩ ≤ 2 ‖Δ u‖²`.
  have gap := sum_dot_le (fun k => deviation (X k) u) near few fun k l => by
    simp only [deviation_apply]
    refine (pairs k l).imp (fun h => h.dot_nonneg (hX k) (hX l) u) fun ⟨hl, hk, h⟩ => ⟨hl, hk, ?_⟩
    obtain h | h := h
    · exact h.dot_ge hF (hX k) (hX l) u
    · linarith [h.dot_ge hF (hX l) (hX k) u, dotProduct_comm (u - average (X k) u) (u - average (X l) u)]
  generalize hg : ∑ k, deviation (X k) u = g at hf gap
  -- For `g = Δ u`, Cauchy–Schwarz turns this into `‖g‖² ≤ 2 ⟨Δ g, g⟩`.
  have young : g ⬝ᵥ g ≤ ∑ k, (deviation (X k) u ⬝ᵥ deviation (X k) u / 4 + deviation (X k) g ⬝ᵥ deviation (X k) g) := by
    rw [congrArg (· ⬝ᵥ g) hg.symm, sum_dotProduct]
    refine sum_le_sum fun k _ => ?_
    rw [(hX k).deviation_dot]
    simp only [dotProduct, sum_div, ← sum_add_distrib]
    exact sum_le_sum fun v _ => by linarith [sq_nonneg (deviation (X k) u v / 2 - deviation (X k) g v)]
  have edges := sum_le_sum fun k (_ : k ∈ univ) => deviation_le hF (X k) g
  rw [sum_add_distrib, ← sum_div] at young
  rw [← mul_sum] at edges
  simp only [hf, add_sub_add_right_eq_sub, Nat.cast_one, one_mul, Fintype.sum_prod_type]
  calc ∑ a, ∑ b, (g a - g b) ^ 2 ≤ ∑ a, ∑ b, (2 * (g a * g a) + 2 * (g b * g b)) :=
        sum_le_sum fun a _ => sum_le_sum fun b _ => by linarith [sq_nonneg (g a + g b)]
    _ = Fintype.card Γ * (4 * (g ⬝ᵥ g)) := by
        simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, dotProduct]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [dot_self_nonneg g]) (by positivity)

end ThresholdCircuits.Tower
