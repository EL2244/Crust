import FoldedRowStatements
/-! Theorem H at the real field sizes and the listed levels. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace JoinedRowChecks
open PolyMultLevels FoldTowerTests FoldedRowStep ClaimLayer.LayerProofs
set_option maxRecDepth 100000
variable {B F : Type} [Field B] [Field F] [Algebra B F] [Fintype B] [Fintype F]

lemma generator_of_cubic (h3 : finrank B F = 3) {ζ : F} (h : ζ ∉ Set.range (algebraMap B F)) : IsGenerator B ζ := by
  have := IntermediateField.isSimpleOrder_of_finrank_prime B F (h3 ▸ Nat.prime_three)
  exact (eq_bot_or_eq_top _).resolve_left fun e => h (IntermediateField.mem_bot.1
    (e ▸ IntermediateField.mem_adjoin_simple_self B ζ))

noncomputable def sp (B : Type) [Field B] (ν : ℕ) : Split B B (Fin ν → Bool) (2 ^ ν) :=
  ⟨X ^ 2 ^ ν, monic_X_pow _, natDegree_X_pow _, by positivity,
    (degreeLT.basis B _).reindex (Fintype.equivFinOfCardEq (by simp)).symm⟩

/-- folded_step_sound joined to a certified level at |F°| = 2^191: 168 and 132 bits; all objects exist. -/
theorem H_row {x : HRow} (hx : x.Holds) (hB : Fintype.card B = 2 ^ 64) (hF : Fintype.card F = 2 ^ 192) :
    (∃ (Z : Finset F) (Dom : Finset B) (ν : ℕ), #Z = 2 ^ 191 ∧ (∀ ζ ∈ Z, ζ ∉ Set.range (algebraMap B F)) ∧ #Dom = x.n ∧
      Nonempty (Split B B (Fin ν → Bool) x.μ) ∧ Nonempty (Basis (Fin 3) B F)) ∧
    ∀ {Rd : Type} [AddCommGroup Rd] [Module F Rd] {ν : ℕ} {Dom : Finset B} (σ : Split B B (Fin ν → Bool) x.μ)
      (θ : Basis (Fin 3) B F) (Z : Finset F), #Z = 2 ^ 191 → (∀ ζ ∈ Z, ζ ∉ Set.range (algebraMap B F)) → #Dom = x.n →
      ∀ (V : Dom → F) (ω : (Fin ν → Bool) → Dual F (F[X] × Rd)) (p : (Fin ν → Bool) → Rd) (c : F),
      ∃ f : (Fin 5 → F) → (Fin 3 → Fin 5 → F) → Table B (Fin 3 × (Fin ν → Bool)) x.H,
      (stepH x.H Z ω c (1 / 2 ^ 168) (1 / 2 ^ 132)).RBR fun o =>
        ∀ G, o.Valid σ θ (θ.coord 0) (fun l => X ^ (l : ℕ)) V p x.N x.As G →
          ∑ u, ω u (PolyMultLevels.fold θ fun a => (f o.χ o.π (a, u) : B[X]), p u) = c ∧
          #{y ∈ passing univ (fun a x => θ.repr (V x) a) (psi σ θ (θ.coord 0) (fun l => X ^ (l : ℕ)) o.ζ o.Z) G |
            ev (σ.word θ (f o.χ o.π)) y ≠ V y} ≤ x.j := by
  obtain ⟨⟨a1, a2, a3, -, a5, a6, k1, k2⟩, k3, k4, -⟩ := hx
  have h3 : finrank B F = 3 := Nat.pow_right_injective Fintype.one_lt_card
    ((Module.card_eq_pow_finrank (K := B) (V := F)).symm.trans (by simp only [hB, hF, ← pow_mul]))
  have : Module.Finite B F := Module.Finite.of_finite
  constructor
  · obtain ⟨Z, z1, z2⟩ := exists_subset_card_eq (s := (univ.image (algebraMap B F))ᶜ) (n := 2 ^ 191) (by
      have := card_image_le (s := univ) (f := algebraMap B F)
      rw [card_compl, hF]; rw [card_univ, hB] at this; omega)
    obtain ⟨D, -, d⟩ := exists_subset_card_eq (s := (univ : Finset B)) (n := x.n) (by rw [card_univ, hB]; omega)
    exact ⟨Z, D, _, z2, fun ζ h => by simpa using z1 h, d, ⟨k1 ▸ sp B _⟩, ⟨finBasisOfFinrankEq B F h3⟩⟩
  intro Rd _ _ ν Dom σ θ Z hZ hg hD V ω p c
  refine folded_step_sound σ θ (fun e => by simpa using LinearMap.congr_fun e (θ 0)) _ (fun l => degree_X_pow _)
    (fun ζ h => generator_of_cubic h3 (hg ζ h)) a1 a2 (hD ▸ a3) (by rwa [hD, hB, hF]) (by rwa [hD]) (ε := 7 / 2 ^ 136)
    (by positivity) ?_ ?_ V ω p c
  · rw [hD, hF, hZ, ← NNReal.coe_le_coe]; simp only [Nat.cast_pow, Nat.cast_ofNat]; push_cast at k3 ⊢; exact k3
  · rw [hZ, ← NNReal.coe_le_coe]; simp only [Nat.cast_pow, Nat.cast_ofNat]; push_cast at k4 ⊢; exact k4

/-- Any Φ = Σ a_j cmp_j(ζ) meets the first rule of fold_weights_extract (a is a scalar at the top component); with R'_i = [b_i](σ) it also meets the second rule for product weights. -/
theorem form_rules {J W : Type} [Fintype J] {μ k₀ : ℕ} (y : ClaimLayer.Layout B B J μ k₀) (ζ : F) (a : J → F) (b : W → F)
    (r : W → B[X]) (hr : ∀ i, aeval ζ (r i) = b i) :
    ∃ Φ : B[X] →+ F, (∀ f, Φ f = ∑ j, a j * aeval ζ (y.cmp f j)) ∧ (∀ g f, Φ (y.lift g * f) = aeval ζ g * Φ f) ∧
      ∀ i f, Φ (y.lift (r i) * f) = ∑ j, b i * a j * aeval ζ (y.cmp f j) := by
  have k : ∀ g f, y.rd (y.lift g * f) = g * y.rd f := fun g => by
    induction g using Polynomial.induction_on with
    | C c => intro f; simp [ClaimLayer.Layout.lift, ← smul_eq_C_mul]
    | add p q hp hq => intro f; simp only [ClaimLayer.Layout.lift, add_comp, Polynomial.map_add, add_mul, map_add] at *; rw [hp, hq]
    | monomial n c h =>
      intro f
      have := h (y.σ.map (algebraMap B B) * f)
      rw [y.rd_σ] at this
      simp only [ClaimLayer.Layout.lift, pow_succ, mul_comp, X_comp, Polynomial.map_mul, mul_assoc] at *
      exact this
  have k2 : ∀ g f, ∑ j, a j * aeval ζ (y.cmp (y.lift g * f) j) = aeval ζ g * ∑ j, a j * aeval ζ (y.cmp f j) := fun g f => by
    rw [mul_sum]; refine sum_congr rfl fun j _ => ?_
    rw [ClaimLayer.Layout.cmp, mul_left_comm (y.β j), k, map_mul, ClaimLayer.Layout.cmp]; ring
  refine ⟨.mk' (fun f => ∑ j, a j * aeval ζ (y.cmp f j)) fun p q => by
    simp only [ClaimLayer.Layout.cmp, mul_add, map_add, sum_add_distrib], fun _ => rfl, k2, fun i f => (k2 _ f).trans ?_⟩
  simp only [hr, mul_sum, mul_assoc]

#print axioms H_row
#print axioms form_rules
end JoinedRowChecks
