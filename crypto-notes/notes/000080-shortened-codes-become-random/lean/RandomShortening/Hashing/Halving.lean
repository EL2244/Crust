import RandomShortening.Hashing.Shrinking
import RandomShortening.Runs

/-!
# Writing the tables down cheaply (Lemma 7.1)

Sifting names a list by naming about `K` rows, and a row in dimension `K` takes about `K` bits to write out. That is too
many. So we first shorten the code in two complementary ways to half the dimension. By induction each half has a short
list, and in a basis adapted to the two halves a row is then written as two list entries. Sifting, with tables written in
this way, gives a list that is as short as those of the halves.
-/

noncomputable section

namespace RandomShortening.Hashing

open Finset Module Submodule

variable {F : Type} [Field F] (p : Params F) {K ω : ℕ}

/-- In a suitable basis, nearly all the rows are on the short list `Ω`. -/
structure ListedInSomeBasis (ν : Law (Fin K → F)) (Ω : Finset (Fin K → F)) : Prop where
  short : #Ω ≤ 2 ^ p.N ^ 5
  misses : ∃ e : (Fin K → F) ≃ₗ[F] Fin K → F, ν.pr (e · ∉ Ω) ≤ p.N ^ 6 / K

/-- The two lists belong to two complementary quotients of the code. -/
def HalvesListed (ν : Law (Fin K → F)) (Ω : Finset (Fin ω → F) × Finset (Fin ω → F)) : Prop :=
  ∃ ψ₁ ψ₂ : Map F K ω, Function.Surjective ψ₁ ∧ (LinearMap.ker ψ₁).map ψ₂ = ⊤ ∧
    ListedInSomeBasis p (ν.map ψ₁) Ω.1 ∧ ListedInSomeBasis p (ν.map ψ₂) Ω.2

/-- A code with a persistent property has two complementary halves with the same property, so their lists can be named. -/
theorem name_halves [Finite F] {𝔅 : CodeClass F} (persistent : Persistent p 𝔅) (small : K ≤ 2 ^ p.κ) (hω : p.N ≤ ω)
    (room : 2 * ω + 3 * p.g ≤ K) {σ : ℝ} (below : CanName σ (𝔅 ω) (ListedInSomeBasis p)) :
    CanName (σ + σ) (𝔅 K) (HalvesListed p (ω := ω)) := by
  obtain ⟨lists, few, listed⟩ := below
  refine ⟨lists ×ˢ lists, ?_, fun ν hν => ?_⟩
  · rw [card_product, Nat.cast_mul, Real.rpow_add two_pos]
    exact mul_self_le_mul_self (Nat.cast_nonneg _) few
  obtain ⟨ψ₁, onto, mem₁⟩ := persistent.exists_onto hν small hω ⊤ (by simp; omega)
  rw [Submodule.map_top] at onto
  have rank := ψ₁.finrank_range_add_finrank_ker
  rw [onto, finrank_top, finrank_fin_fun, finrank_fin_fun] at rank
  obtain ⟨ψ₂, complementary, mem₂⟩ := persistent.exists_onto hν small hω (LinearMap.ker ψ₁) (by omega)
  obtain ⟨Ω₁, named₁, h₁⟩ := listed _ mem₁
  obtain ⟨Ω₂, named₂, h₂⟩ := listed _ mem₂
  exact ⟨(Ω₁, Ω₂), mem_product.2 ⟨named₁, named₂⟩, ψ₁, ψ₂, LinearMap.range_eq_top.1 onto, complementary, h₁, h₂⟩

/-- An onto map is, in a suitable basis, the projection to a factor. -/
theorem exists_equiv_fst_eq {V W W' : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V] [AddCommGroup W]
    [Module F W] [AddCommGroup W'] [Module F W'] [FiniteDimensional F W'] {ψ : V →ₗ[F] W}
    (onto : Function.Surjective ψ) (dim : finrank F W + finrank F W' = finrank F V) :
    ∃ e : V ≃ₗ[F] W × W', ∀ x, (e x).1 = ψ x := by
  have rank := ψ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 onto, finrank_top] at rank
  have e : LinearMap.ker ψ ≃ₗ[F] W' := .ofFinrankEq _ _ (by omega)
  obtain ⟨lift, lifts⟩ := ψ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 onto)
  obtain ⟨split, -, snd⟩ := ψ.exact_subtype_ker_map.splitSurjectiveEquiv (injective_subtype _) ⟨lift, lifts⟩
  exact ⟨split ≪≫ₗ .prodComm .. ≪≫ₗ .prodCongr (.refl ..) e, fun x => (LinearMap.congr_fun snd x).symm⟩

open Classical in
/-- Write a vector as an entry of the list if it is one, and in full otherwise. -/
theorem exists_sourceCode_of_list {V : Type} [Fintype V] {L : Finset V} {len full : ℕ} (hL : #L ≤ 2 ^ len)
    (hV : Fintype.card V ≤ 2 ^ full) :
    ∃ c : SourceCode V, ∀ ν : Law V, ν.ex c.length ≤ len + 1 + ν.pr (· ∉ L) * full := by
  have half {S : Finset V} {n : ℕ} (h : #S ≤ 2 ^ n) : ∑ _x ∈ S, (2 : ℝ) ^ (-(n + 1 : ℝ)) ≤ 1 / 2 := by
    have h : (#S : ℝ) ≤ 2 ^ n := by exact_mod_cast h
    rw [sum_const, nsmul_eq_mul, Real.rpow_neg zero_le_two, Real.rpow_add two_pos, Real.rpow_one, Real.rpow_natCast,
      ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  refine ⟨⟨fun x => if x ∉ L then full + 1 else len + 1, fun x => by split_ifs <;> positivity, ?_⟩, fun ν => ?_⟩
  · rw [← sum_add_sum_compl L, sum_congr rfl fun x hx => by rw [ite_eq_right (not_not.2 hx)],
      sum_congr (s₁ := Lᶜ) rfl fun x hx => by rw [ite_eq_left (mem_compl.1 hx)]]
    linarith [half hL, half ((card_le_univ Lᶜ).trans hV)]
  · rw [Law.ex_ite]
    linarith [mul_nonneg (ν.pr_nonneg (· ∉ L)) len.cast_nonneg]

variable [Fintype F]

/-- Lists for two complementary halves of a code make its rows cheap to write, in a suitable basis. -/
theorem exists_sourceCode_of_halves (half : 2 * ω ≤ K) (nearly : K ≤ 2 * ω + p.N) (hω : p.N ≤ ω)
    {Ω₁ Ω₂ : Finset (Fin ω → F)} (short₁ : #Ω₁ ≤ 2 ^ p.N ^ 5) (short₂ : #Ω₂ ≤ 2 ^ p.N ^ 5) :
    ∃ c : SourceCode (Fin K → F), ∀ ν : Law (Fin K → F), HalvesListed p ν (Ω₁, Ω₂) →
      ∃ e : (Fin K → F) ≃ₗ[F] Fin K → F, (ν.map e).ex c.length ≤ p.N ^ 7 := by
  classical
  have sizes := p.sizes
  have card (n : ℕ) : Fintype.card (Fin n → F) ≤ 2 ^ (p.a * n) := by
    simpa [pow_mul] using Nat.pow_le_pow_left p.card_le n
  have basis : (((Fin ω → F) × (Fin ω → F)) × (Fin (K - 2 * ω) → F)) ≃ₗ[F] Fin K → F :=
    .ofFinrankEq _ _ (by simp only [finrank_prod, finrank_fin_fun]; omega)
  obtain ⟨c, hc⟩ := exists_sourceCode_of_list (L := ((Ω₁ ×ˢ Ω₂) ×ˢ univ).image basis)
    (len := p.N ^ 5 + p.N ^ 5 + p.N ^ 5) (card_image_le.trans (by
      simp only [card_product, card_univ, pow_add]
      refine Nat.mul_le_mul (Nat.mul_le_mul short₁ short₂) ((card _).trans (Nat.pow_le_pow_right two_pos ?_))
      exact (Nat.mul_le_mul (by omega) (by omega) : _ ≤ p.N * p.N).trans
        (sq p.N ▸ Nat.pow_le_pow_right (by omega) (by decide)))) (card K)
  refine ⟨c, fun ν ⟨ψ₁, ψ₂, onto, complementary, ⟨_, e₁, misses₁⟩, ⟨_, e₂, misses₂⟩⟩ => ?_⟩
  have jointly : Function.Surjective ((e₁.toLinearMap ∘ₗ ψ₁).prod (e₂.toLinearMap ∘ₗ ψ₂)) := fun (w₁, w₂) => by
    obtain ⟨x, hx⟩ := onto (e₁.symm w₁)
    obtain ⟨y, hy₁, hy₂⟩ := complementary.ge (mem_top (x := e₂.symm w₂ - ψ₂ x))
    refine ⟨x + y, Prod.ext (?_ : e₁ (ψ₁ _) = w₁) (?_ : e₂ (ψ₂ _) = w₂)⟩
    · rw [map_add ψ₁, hx, LinearMap.mem_ker.1 hy₁, add_zero, e₁.apply_symm_apply]
    · rw [map_add ψ₂, hy₂, add_sub_cancel, e₂.apply_symm_apply]
  obtain ⟨e, he⟩ := exists_equiv_fst_eq (W' := Fin (K - 2 * ω) → F) jointly
    (by simp only [finrank_prod, finrank_fin_fun]; omega)
  refine ⟨e.trans basis, (hc _).trans ?_⟩
  have misses : (ν.map (e.trans basis)).pr (· ∉ ((Ω₁ ×ˢ Ω₂) ×ˢ univ).image basis) ≤ p.N ^ 6 / ω + p.N ^ 6 / ω := by
    refine (ν.pr_le_add fun x hx => not_and_or.1 fun both => hx ?_).trans (add_le_add misses₁ misses₂)
    exact mem_image_of_mem basis (a := e x) (mem_product.2 ⟨he x ▸ mem_product.2 both, mem_univ _⟩)
  have ω_pos : (0 : ℝ) < ω := Nat.cast_pos.2 (by omega)
  have full : ((p.a * K : ℕ) : ℝ) ≤ p.a * (3 * ω) := by exact_mod_cast Nat.mul_le_mul_left _ (by omega)
  have total : p.N ^ 5 + p.N ^ 5 + p.N ^ 5 + 1 + 6 * p.a * p.N ^ 6 ≤ p.N ^ 7 := by
    have : p.N ^ 5 < p.N ^ 6 := Nat.pow_lt_pow_right (by omega) (by decide)
    calc _ ≤ (3 + 6 * p.a) * p.N ^ 6 := by rw [Nat.add_mul]; omega
      _ ≤ _ := (Nat.mul_le_mul_right _ (by omega)).trans_eq (pow_succ' p.N 6).symm
  refine (add_le_add le_rfl (mul_le_mul misses full (Nat.cast_nonneg _) (by positivity))).trans ?_
  rw [show ((p.N : ℝ) ^ 6 / ω + p.N ^ 6 / ω) * (p.a * (3 * ω)) = 6 * p.a * p.N ^ 6 by field_simp; ring]
  exact_mod_cast total

/-- **Halving.** Suppose that a persistent property does not depend on the basis, and gives a short list to every code
whose rows are cheap to write. Then it gives a short list to every code. -/
theorem lists_by_halving {𝔅 : CodeClass F} (persistent : Persistent p 𝔅)
    (invariant : ∀ {K}, ∀ ν ∈ 𝔅 K, ∀ e : (Fin K → F) ≃ₗ[F] Fin K → F, ν.map e ∈ 𝔅 K)
    (sifting : ∀ K, p.N ≤ K → K ≤ 2 ^ p.κ → ∀ c : SourceCode (Fin K → F),
      CanName (p.N ^ 17 * K) {ν | ν ∈ 𝔅 K ∧ ν.ex c.length ≤ p.N ^ 7} (ListedInSomeBasis p))
    (hK : K ≤ 2 ^ p.κ) : CanName (p.κ * (p.N ^ 17 * K)) (𝔅 K) (ListedInSomeBasis p) := by
  have sizes := p.sizes
  -- In a small dimension the list of all vectors will do.
  have everything {K : ℕ} (hK : K ≤ 3 * p.N) : CanName 0 (𝔅 K) (ListedInSomeBasis p) := by
    refine .const univ fun ν _ => ⟨?_, .refl .., by simp; positivity⟩
    have : p.a * K ≤ p.N ^ 5 := (Nat.mul_le_mul (by omega) (hK.trans (Nat.mul_le_mul_right _ (by omega))) :
      _ ≤ p.N * (p.N * p.N)).trans (pow_three p.N ▸ Nat.pow_le_pow_right (by omega) (by decide))
    refine le_trans ?_ (Nat.pow_le_pow_right two_pos this)
    simpa [pow_mul] using Nat.pow_le_pow_left p.card_le K
  suffices ∀ depth K : ℕ, K ≤ 2 ^ depth → K ≤ 2 ^ p.κ → CanName (depth * (p.N ^ 17 * K)) (𝔅 K) (ListedInSomeBasis p) from
    this _ K hK hK
  intro depth
  induction depth with
  | zero => exact fun K hK _ => (everything (by omega)).mono (by positivity)
  | succ depth ih =>
    intro K hK small
    rcases le_or_gt K (3 * p.N) with tiny | large
    · exact (everything tiny).mono (by positivity)
    obtain ⟨ω, hω⟩ : ∃ ω, ω = (K - 3 * p.g) / 2 := ⟨_, rfl⟩
    -- Name the lists of two halves, and then sift.
    have halves := name_halves p persistent small (by omega) (by omega) (ih ω (by omega) (by omega))
    refine (halves.bind (σ' := p.N ^ 17 * K) fun Ω => .of_nonempty ?_).mono ?_
    · rintro _ ⟨-, _, _, -, -, h₁, h₂⟩
      obtain ⟨c, hc⟩ := exists_sourceCode_of_halves p (K := K) (by omega) (by omega) (by omega) h₁.short h₂.short
      obtain ⟨lists, few, listed⟩ := sifting K (by omega) small c
      refine ⟨lists, few, fun ν ⟨hν, hΩ⟩ => ?_⟩
      obtain ⟨e, cheap⟩ := hc ν hΩ
      obtain ⟨Ω, hΩ, short, e', misses⟩ := listed _ ⟨invariant ν hν e, cheap⟩
      exact ⟨Ω, hΩ, short, e.trans e', misses⟩
    · have : (2 * ω : ℝ) ≤ K := by exact_mod_cast (by omega : 2 * ω ≤ K)
      calc _ = depth * (p.N ^ 17 * (2 * ω : ℝ)) + p.N ^ 17 * K := by ring
        _ ≤ _ := by rw [Nat.cast_succ, add_one_mul]; gcongr

end RandomShortening.Hashing
