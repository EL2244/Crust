import BeyondAlekhnovich.UniformNoise.Compress
import BeyondAlekhnovich.UniformFactor.Absorb
import BeyondAlekhnovich.MatrixPads

/-!
# Pads whose noise is uniform inside its border

The noise of a matrix pad is the sum of two arms. Each is a matrix of low rank when the members are laid side by side or
stacked, so each can be absorbed into a product with a fresh uniform factor.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Cryptography Filter Shared

section
variable {J N w : ℕ}

/-- The family whose members, laid side by side, form the given matrix. -/
def ofSideBySide : (Fin N → Fin J × Fin N → F2) →ₗ[F2] Fin J → Mat N :=
  F2.linearMap (.mk' (fun M j => Matrix.of fun r c => M r (j, c)) fun _ _ => rfl)

/-- The family whose members, stacked, form the transpose of the given matrix. -/
def ofStacked : (Fin N → Fin J × Fin N → F2) →ₗ[F2] Fin J → Mat N :=
  F2.linearMap (.mk' (fun M j => Matrix.of fun r c => M c (j, r)) fun _ _ => rfl)

theorem borderProduct_eq_arms (P : Arms N w w) (Q : Filling J N w w) : borderProduct P Q =
    ofSideBySide (leftMul (fun r k => P.1 r k) fun k (p : Fin J × Fin N) => Q.1 p.1 k p.2) +
      ofStacked (leftMul (fun c k => P.2 k c) fun k (p : Fin J × Fin N) => Q.2 p.1 p.2 k) :=
  funext fun j => Matrix.ext fun r c =>
    show ∑ k, P.1 r k * Q.1 j k c + ∑ k, Q.2 j r k * P.2 k c = ∑ k, P.1 r k * Q.1 j k c + ∑ k, P.2 k c * Q.2 j r k by
      simp only [mul_comm]

/-- The border whose two arms are spanned by the columns of `L₁` and `L₂`. -/
theorem sup_arms (L₁ L₂ : Fin N → Fin w → F2) :
    LinearMap.range (ofSideBySide (J := J) ∘ₗ leftMul L₁) ⊔ LinearMap.range (ofStacked ∘ₗ leftMul L₂) =
      insideBorder J (Matrix.of L₁, Matrix.of fun k c => L₂ c k) := by
  refine Submodule.ext fun E => Submodule.mem_sup.trans ⟨?_, ?_⟩
  · rintro ⟨_, ⟨Q₁, rfl⟩, _, ⟨Q₂, rfl⟩, rfl⟩
    exact ⟨(fun j => .of fun k c => Q₁ k (j, c), fun j => .of fun r k => Q₂ k (j, r)), borderProduct_eq_arms ..⟩
  · rintro ⟨Q, rfl⟩
    exact ⟨_, ⟨fun k p => Q.1 p.1 k p.2, rfl⟩, _, ⟨fun k p => Q.2 p.1 p.2 k, rfl⟩,
      (borderProduct_eq_arms (Matrix.of L₁, Matrix.of fun k c => L₂ c k) Q).symm⟩

theorem Thin.exists_borderProduct {ε : ℝ} {E : Fam (Fin J) (Fin N) (Fin N)} (h : Thin ε E) (le : ε * N ≤ w) :
    ∃ (P : Arms N w w) (Q : Filling J N w w), (fun j => Matrix.of (E j)) = borderProduct P Q := by
  obtain ⟨A, B, hA, hB, h⟩ := h
  obtain ⟨P₁, Q₁, hA⟩ := RankLE.exists_factors hA (Fin w) (Nat.floor_le_of_le (by simpa using le))
  obtain ⟨P₂, Q₂, hB⟩ := RankLE.exists_factors hB (Fin w) (Nat.floor_le_of_le (by simpa using le))
  exact ⟨(.of P₁, .of fun k c => P₂ c k), (fun j => .of fun k c => Q₁ k (j, c), fun j => .of fun r k => Q₂ k (j, r)),
    funext fun j => Matrix.ext fun r c => by simp [h, hA, hB, Matrix.mul_apply, mul_comm]⟩

end

/-- **Proposition 10.1(a).** The matrix pads, with their noise written as a product. -/
theorem product_pads (hard : Assumption) (θ : ℕ) : ∃ k, ∀ d, ∀ᶠ u in atTop, ∀ m, m = u + θ →
    ∃ pad : ∀ n, Law ((Fin (n ^ k) → Fin (n ^ d) → Mat (n ^ m)) × (Fin (n ^ d) → Mat (n ^ m))), LooksUniform pad ∧
      ∀ᶠ n in atTop, ∀ x ∈ (pad n).support,
        ∃ (ψ : Str (n ^ k)) (P : Arms (n ^ m) (n ^ u) (n ^ u)) (Q : Filling (n ^ d) (n ^ m) (n ^ u) (n ^ u)),
          x.2 = combine x.1 ψ + borderProduct P Q := by
  obtain ⟨k, pads⟩ := matrix_pads hard θ
  refine ⟨k, fun d => ?_⟩
  obtain ⟨m₀, pads⟩ := eventually_atTop.1 (pads d)
  filter_upwards [eventually_ge_atTop m₀] with u hu m hm
  obtain ⟨pad, looks, form⟩ := pads m (by omega)
  refine ⟨pad, looks, ?_⟩
  filter_upwards [form, eventually_gt_atTop 0] with n form hn x hx
  obtain ⟨ψ, E, thin, eq⟩ := form x hx
  obtain ⟨P, Q, product⟩ := thin.exists_borderProduct (w := n ^ u) (le_of_eq (by
    have : (n : ℝ) ≠ 0 := by positivity
    push_cast [hm, pow_add]
    field_simp))
  exact ⟨ψ, P, Q, product ▸ eq⟩

/-- Step 1: pads whose noise is uniform inside a secret border. -/
theorem border_pads (hard : Assumption) (θ : ℕ) : ∃ k : ℕ → ℕ, PolyBounded k ∧ ∀ d, ∀ᶠ u in atTop, ∀ m, m = u + θ →
    HasCosetPad (V := fun n => Fin (n ^ d) → Mat (n ^ m)) k fun n S F =>
      F = 0 ∧ ∃ P : Arms (n ^ m) (n ^ (u + 1)) (n ^ (u + 1)), S = insideBorder (n ^ d) P := by
  obtain ⟨k, pads⟩ := product_pads hard θ
  obtain ⟨a, absorb⟩ := absorb hard θ
  refine ⟨fun n => n ^ k + n ^ a + n ^ a, by fun_prop, fun d => ?_⟩
  filter_upwards [pads d, eventually_ge_atTop 4] with u pads hu m hm
  obtain ⟨pad, looks, form⟩ := pads m hm
  have start := CanLookUniform.hasCosetPad (V := fun n => Fin (n ^ d) → Mat (n ^ m)) (k := fun n => n ^ k)
    (P := fun n E => ∃ A B, RankLE A ((n : ℝ) ^ u) ∧ RankLE B ((n : ℝ) ^ u) ∧ E = ofSideBySide A + ofStacked B)
    ⟨pad, looks.given, form.mono fun n form x hx => by
      obtain ⟨ψ, P, Q, eq⟩ := form x hx
      have rank (L : Fin (n ^ m) → Fin (n ^ u) → F2) (W : Fin (n ^ u) → Fin (n ^ d) × Fin (n ^ m) → F2) :
          RankLE (leftMul L W) ((n : ℝ) ^ u) := .of_factors L W (by simp) fun _ _ => rfl
      exact ⟨ψ, _, ⟨_, _, rank .., rank .., borderProduct_eq_arms P Q⟩, eq⟩⟩
  have first := absorb (V := fun n => Fin (n ^ d) → Mat (n ^ m)) (.digits m) (fun _ => ofSideBySide) u
    (Q := fun n S F => ∃ (L : Fin (n ^ m) → Fin (n ^ (u + 1)) → F2) (B : _),
      S = LinearMap.range (ofSideBySide ∘ₗ leftMul L) ∧ RankLE B ((n : ℝ) ^ u) ∧ F = ofStacked B)
    hu hm.le (PolyBounded.id.pow k) start (.of_forall fun n => by
      rintro _ _ ⟨rfl, A, B, hA, hB, rfl⟩
      exact ⟨A, _, hA, rfl, fun L => ⟨L, B, bot_sup_eq _, hB, rfl⟩⟩)
  refine absorb (V := fun n => Fin (n ^ d) → Mat (n ^ m)) (.digits m) (fun _ => ofStacked) u hu hm.le
    ((PolyBounded.id.pow k).add (PolyBounded.id.pow a)) first (.of_forall fun n => ?_)
  rintro _ _ ⟨L, B, rfl, hB, rfl⟩
  exact ⟨B, 0, hB, (add_zero _).symm, fun L' => ⟨rfl, _, sup_arms L L'⟩⟩

end BeyondAlekhnovich
