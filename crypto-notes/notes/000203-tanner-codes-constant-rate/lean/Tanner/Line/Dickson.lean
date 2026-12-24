import Tanner.Line.Translations

/-!
# Dickson's theorem: the steps generate `SL₂ (K)`

The paper quotes Dickson's list of the subgroups of `PSL₂ (K)`. We prove only the case that is needed. Let `T` be the
additive group of the translations that the steps generate. By `Translations.lean`, `T ∪ {∞}` is the orbit of `∞`,
so `T` is closed under `y ↦ 1 / y`. Hua's identity builds products out of sums and reciprocals, and gives `T = F (z)`.
-/

noncomputable section

namespace Tanner
open SL₂ Dickson
open scoped MatrixGroups

variable {F K : Type} [Field F] [Field K] [Algebra F K] {z : K}

/-- **Hua's identity** `a² / b = a - 1 / (1 / a + 1 / (b - a))`: an additive group that is closed under reciprocals is
closed under `a² / b`. -/
theorem Dickson.sq_div_mem {T : AddSubgroup K} (closed : ∀ y ∈ T, y⁻¹ ∈ T) {a b : K} (ha : a ∈ T) (hb : b ∈ T) :
    a ^ 2 / b ∈ T := by
  by_cases ha₀ : a = 0
  · simp [ha₀, T.zero_mem]
  by_cases hb₀ : b = 0
  · simp [hb₀, T.zero_mem]
  by_cases hab : b - a = 0
  · rwa [sub_eq_zero.1 hab, sq, mul_div_cancel_right₀ _ ha₀]
  have hua : a ^ 2 / b = a - (a⁻¹ + (b - a)⁻¹)⁻¹ := by rw [inv_add_inv ha₀ hab, add_sub_cancel]; field
  exact hua ▸ T.sub_mem ha (closed _ (T.add_mem (closed a ha) (closed _ (T.sub_mem hb ha))))

/-- An additive subgroup of `F (z)` that contains `F` and `z F`, and is closed under multiplication by `z²`, is
everything. -/
theorem Dickson.mem_of_adjoin_eq_top (generates : Algebra.adjoin F {z} = ⊤) {T : AddSubgroup K}
    (even : ∀ t, algebraMap F K t ∈ T) (odd : ∀ t, algebraMap F K t * z ∈ T) (step : ∀ y ∈ T, y * z ^ 2 ∈ T) (x : K) :
    x ∈ T := by
  have monomials (t : F) (n : ℕ) : algebraMap F K t * z ^ n ∈ T ∧ algebraMap F K t * z ^ (n + 1) ∈ T := by
    induction n with
    | zero => simp [even, odd]
    | succ n ih => exact ⟨ih.2, by simpa only [mul_assoc, ← pow_add] using step _ ih.1⟩
  obtain ⟨p, rfl⟩ := Algebra.adjoin_mem_exists_aeval F z (a := x) (generates ▸ Algebra.mem_top)
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact map_add (Polynomial.aeval z) p q ▸ T.add_mem hp hq
  | monomial n t => simpa using (monomials t n).1

/-- **Dickson's theorem.** If `|F| > 3` and `K = F (z)`, then the matrices `!![1, t / z; 0, 1]` and `!![1, 0; t, 1]`
with `t ∈ F` lie in no proper subgroup of `SL₂ (K)`. -/
theorem SL₂.eq_top_of_steps_mem [Fintype F] [Fintype K] (large : 3 < Fintype.card F) (hz : z ≠ 0)
    (generates : Algebra.adjoin F {z} = ⊤) {G : Subgroup SL(2, K)} (mem : ∀ i t, steps F z i t ∈ G) : G = ⊤ := by
  have up (t : F) : algebraMap F K t / z ∈ translations G := mem 0 t
  have down (t : F) : lower (algebraMap F K t) ∈ G := mem 1 t
  have down₁ : lower 1 ∈ G := map_one (algebraMap F K) ▸ down 1
  have many : 3 < Nat.card (translations G) := (Nat.card_eq_fintype_card (α := F) ▸ large).trans_le <|
    Nat.card_le_card_of_injective (fun t => (⟨_, up t⟩ : translations G)) fun _ _ h => by simpa [hz] using h
  have orbit {g : SL(2, K)} := div_mem_translations G many down₁ one_ne_zero (g := g)
  -- The step by `1 / t` takes `∞` to `t`.
  have even (t : F) : algebraMap F K t ∈ translations G := by
    by_cases ht : t = 0
    · simp [ht]
    · simpa using orbit (down t⁻¹) (by simp [ht])
  have one : 1 ∈ translations G := by simpa using even 1
  -- Three steps take `∞` to `1`, to `y - 1` and to `1 - 1 / y`.
  have reciprocal (y : K) (hy : y ∈ translations G) : y⁻¹ ∈ translations G := by
    by_cases hy₀ : y = 0
    · simp [hy₀]
    have product : (lower 1 * upper (y - 1 - 1) * lower 1).val = !![y - 1, y - 2; y, y - 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
    have := orbit (G.mul_mem (G.mul_mem down₁ (sub_mem (sub_mem hy one) one : _ ∈ translations G)) down₁)
    rw [product] at this
    simpa [sub_div, hy₀] using sub_mem one (this hy₀)
  have odd (t : F) : algebraMap F K t * z ∈ translations G := by simpa [mul_comm] using reciprocal _ (up t⁻¹)
  have all_upper : ∀ b, upper b ∈ G := mem_of_adjoin_eq_top generates even odd fun y hy => by
    simpa [mul_comm] using sq_div_mem reciprocal (odd 1) (reciprocal y hy)
  -- Conjugation by `w = !![0, -1; 1, 0]` turns the upper unitriangular matrices into the lower ones.
  have all_lower (c : K) : lower c ∈ G := by
    let w : SL(2, K) := upper (-1) * lower 1 * upper (-1)
    have hw : w ∈ G := G.mul_mem (G.mul_mem (all_upper _) down₁) (all_upper _)
    have conj : lower c * w = w * upper (-c) := Subtype.ext (by simp [w])
    exact (G.mul_mem_cancel_right hw).1 (conj ▸ G.mul_mem hw (all_upper _))
  refine top_unique fun g _ => Matrix.SL2.transvection_induction (· ∈ G) (fun i j ne c => ?_) (fun _ _ => mul_mem) g
  fin_cases i <;> fin_cases j
  exacts [absurd rfl ne, all_upper c, all_lower c, absurd rfl ne]

end Tanner
