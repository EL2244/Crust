import SumsOfProducts.Referee.Exposing
import SumsOfProducts.Referee.Decoder

/-!
# From one degree to a fraction (Lemma 7.6)

Encode the few bits of `x` in a monomial with a linear code, and pair each bit of the codeword with `γ` of the
monomial's bits of `y`. The referee knows each such product up to an error of degree `γ - 1`, and runs the decoder on
them. A term is left over only if it has many errors, and each error saves one degree.
-/

noncomputable section

namespace SumsOfProducts.Referee

open Set Submodule

variable {Ω I J O : Type} [Fintype I] [Fintype J] {γ : ℕ} {B : O → I → J → 𝔽₂}

section

variable (x : I → Ω → 𝔽₂) (y : J → Ω → 𝔽₂) (w : O → Ω → 𝔽₂)

/-- In Definition 7.2(a) one may take any linear form in `x` and any polynomial in `y`. -/
theorem Exposing.mul_mem (h : Exposing γ B) {α f : Ω → 𝔽₂} (hα : α ∈ polys γ (range y)) (hf : f ∈ span 𝔽₂ (range x)) :
    α * f ∈ (scene B x y w).visible ⊔ (scene B x y w).low (γ - 1) := by
  refine mul_mem_of_mem_span hf ?_
  rintro _ ⟨i, rfl⟩
  rw [mul_comm]
  refine (mem_comap (f := LinearMap.mulLeft 𝔽₂ (x i))).1 (polys_range_le (fun S short => ?_) hα)
  obtain full | less := short.eq_or_lt
  · exact h Ω x y w i S full
  · exact mem_sup_right (mul_mem_mul (subset_determined (.inl ⟨i, rfl⟩))
      (prod_mem_polys (by omega) fun j _ => subset_affine ⟨j, rfl⟩))

/-- The referee runs the decoder of a code of length `μ` that corrects `e` errors. -/
theorem Exposing.decode (h : Exposing (γ + 1) B) {μ e : ℕ} (T : Finset I) (long : 8 * (T.card + e) ≤ μ)
    {α : Fin μ → Ω → 𝔽₂} (hα : ∀ k, α k ∈ polys (γ + 1) (range y)) :
    (∏ i ∈ T, x i) * ∏ k, α k ∈ (scene B x y w).visible ⊔ (scene B x y w).low (μ * (γ + 1) - (e + 1)) := by
  classical
  obtain ⟨G, far⟩ := exists_linear_code T (Fin μ) e (by simpa using long)
  obtain ⟨Θ, ψ, identity⟩ := decoder_identity (fun ξ : T → 𝔽₂ => ∏ i, ξ i) _ far
  have exposed (k) := mem_sup.1 <| h.mul_mem x y w (hα k) (f := ∑ i : T, G i k • x i)
    (Submodule.sum_mem _ fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩))
  choose v v_visible ε ε_low split using exposed
  have decoded : (∏ i ∈ T, x i) * ∏ k, α k = (fun ω => Θ (α · ω) (v · ω)) -
      ∑ A : Finset (Fin μ) with e < A.card, (fun ω => ψ A fun i => x i ω) * ((∏ k ∈ A, ε k) * ∏ k ∈ Aᶜ, α k) := by
    funext ω
    have received (k) : v k ω = α k ω * ∑ i : T, G i k * x i ω + ε k ω := by
      have := congrFun (split k) ω
      simp only [Pi.add_apply, Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      rw [← this, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    simp only [Pi.sub_apply, Pi.mul_apply, Finset.sum_apply, Finset.prod_apply, received]
    rw [identity (fun i => x i ω) (α · ω) (ε · ω), add_sub_cancel_right, Finset.prod_coe_sort T (x · ω)]
  rw [decoded]
  refine sub_mem_sup (fun ω ω' same => ?_) (Submodule.sum_mem _ fun A many => ?_)
  · exact congrArg₂ Θ (funext fun k => Scene.polys_le_visible (s := scene B x y w) (hα k) ω ω' same)
      (funext fun k => v_visible k ω ω' same)
  · have coefficient : (fun ω => ψ A fun i => x i ω) ∈ (scene B x y w).low 0 :=
      Scene.hidden_le_low (comp_mem_determined _ fun i => subset_determined (.inl ⟨i, rfl⟩))
    refine Scene.low_mono ?_ (Scene.mul_mem_low coefficient (Scene.mul_mem_low
      (Scene.prod_mem_low (d := γ) fun k _ => ε_low k) (Scene.prod_mem_low fun k _ => Scene.polys_le_low (hα k))))
    have all : A.card + Aᶜ.card = μ := by simp
    have degree : A.card * γ + Aᶜ.card * (γ + 1) + A.card = μ * (γ + 1) := by linear_combination (γ + 1) * all
    have := (Finset.mem_filter.1 many).2
    omega

end

/-- **Lemma 7.6.** A map that lowers the degree `γ` by one lowers every degree by the fraction `1 / (32 γ)`. -/
theorem Exposing.fraction (h : Exposing γ B) (pos : 0 < γ) : ExposingFraction (32 * γ) B := by
  intro Ω x y w t d heavy
  have many : 32 * t ≤ d / γ := (Nat.le_div_iff_mul_le pos).2 (by rwa [mul_right_comm])
  obtain rfl | t_pos := Nat.eq_zero_or_pos t
  · rw [polys, pow_zero, one_mul]
    exact le_sup_of_le_left (Scene.polys_le_visible (s := scene B x y w))
  have blocks : polys t (range x) * polys γ (range y) ^ (d / γ) ≤
      (scene B x y w).visible ⊔ (scene B x y w).low (d / γ * γ - (d / γ / 32 + 1)) := by
    obtain ⟨γ, rfl⟩ : ∃ γ', γ = γ' + 1 := ⟨γ - 1, by omega⟩
    refine mul_le.2 fun f hf m hm => ?_
    refine (mem_comap (f := LinearMap.mulRight 𝔽₂ m)).1 (polys_range_le (fun T short => ?_) hf)
    rw [mem_comap, LinearMap.mulRight_apply]
    refine (mem_comap (f := LinearMap.mulLeft 𝔽₂ (∏ i ∈ T, x i))).1 (pow_le_of_prod_mem (fun α hα => ?_) hm)
    exact h.decode x y w T (by omega) hα
  have parts : polys d (range y) = polys γ (range y) ^ (d / γ) * polys (d % γ) (range y) := by
    rw [polys, polys, polys, ← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [parts, ← mul_assoc]
  refine (mul_le_mul' blocks le_rfl).trans
    ((Scene.sup_mul_polys_le (s := scene B x y w)).trans (sup_le_sup_left (Scene.low_mono ?_) _))
  rw [shrink, mul_comm 32, ← Nat.div_div_eq_div_mul]
  have := Nat.div_add_mod' d γ
  have := Nat.le_mul_of_pos_right (d / γ) pos
  omega

end SumsOfProducts.Referee
