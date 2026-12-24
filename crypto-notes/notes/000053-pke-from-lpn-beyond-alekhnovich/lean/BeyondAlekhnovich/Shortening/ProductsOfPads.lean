import BeyondAlekhnovich.Shortening.Operators
import BeyondAlekhnovich.Rewriting.Rule

/-!
# Products of one-time pads (Lemma 13.6, Step 4)

By the rewriting rule each pad is the sum of a map whose image is spanned by a few public matrices `U ν`, and a map of
low rank. Multiply out a tensor product of `N + ρ'` pads. A term either has `N` factors of the first kind, and then it
splits off `N` small Kronecker factors, or it has `ρ'` factors of the second kind, and then it is thin noise.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity

namespace Shortening
variable {ι J M S X Y Y' R C : Type} {N ρ ρ' : ℕ} [Fintype M]

theorem sum_mul_sum_pairs {α β : Type} [Fintype α] [Fintype β] (f : α → F2) (g : β → F2) :
    (∑ a, f a) * ∑ b, g b = ∑ p : α × β, f p.1 * g p.2 := by
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

/-! ## Terms of low rank -/

/-- A short sum of Kronecker products as in (13.4): the first row digits `X` belong to the first factor, and the first
column digits `X` to the second. -/
def separated (A : Fam M (J × X) Y') : Fam M R (X × Y) →ₗ[F2] Fam J (X × R) (X × Y × Y') :=
  F2.linearMap <| .mk' (fun V j r c => ∑ ν, A ν (j, r.1) c.2.2 * V ν r.2 (c.1, c.2.1))
    fun _ _ => by funext j r c; simp [mul_add, Finset.sum_add_distrib]

theorem separated_apply (A : Fam M (J × X) Y') (V : Fam M R (X × Y)) (j : J) (r : X × R) (c : X × Y × Y') :
    separated A V j r c = ∑ ν, A ν (j, r.1) c.2.2 * V ν r.2 (c.1, c.2.1) := rfl

/-- A map of low rank turns such a family into thin noise. -/
theorem thin_act [Fintype J] [Fintype X] [Fintype Y] [Fintype Y'] [Fintype R] (A : Fam M (J × X) Y')
    (V : Fam M R (X × Y)) {K : Op X} {ε : ℝ} (hε : 0 ≤ ε) (hK : Narrow ε K)
    (tall : Fintype.card X * Fintype.card Y ≤ Fintype.card R) : Thin (ε * Fintype.card M) (act (separated A V) K) := by
  obtain ⟨κ, _, L, Q, rank, eq⟩ := hK.factorization
  refine Thin.of_columns (by positivity) (RankLE.of_factors_along (κ := κ × M) (fun _ => ()) (fun p => p.2.2.1)
    (fun r k y => ∑ a, L (r.1, a) k.1 * V k.2 r.2 (a, y)) (fun k _ p => ∑ b, Q k.1 (p.2.1, b) * A k.2 (p.1, b) p.2.2.2)
    ?_ fun r p => ?_)
  · have tall : (Fintype.card X * Fintype.card Y : ℝ) ≤ Fintype.card R := by exact_mod_cast tall
    simp only [Fintype.card_prod, Nat.cast_mul, Fintype.card_unit, Nat.cast_one, one_mul] at rank ⊢
    calc (Fintype.card κ * Fintype.card M * Fintype.card Y : ℝ)
        ≤ ε * (Fintype.card X * Fintype.card X) * Fintype.card M * Fintype.card Y := by gcongr
      _ = ε * Fintype.card M * (Fintype.card X * (Fintype.card X * Fintype.card Y)) := by ring
      _ ≤ _ := by gcongr
  · simp only [act_apply, separated_apply, eq, sum_mul_sum_pairs]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

/-! ## Terms with small Kronecker factors -/

/-- The family `U_I(Γ)` of (13.3). The bijection `I` picks `N` of the positions, and each of these holds a matrix
`U ν`. -/
def smallFactors (I : Fin N ⊕ Fin ρ' ≃ Fin ρ) (U : Fam M S S) :
    Positioned ρ' (J × (Fin N → M)) S R C →ₗ[F2] Positioned ρ J S R C :=
  F2.linearMap <| .mk' (fun Γ j r c => ∑ ν : Fin N → M, (∏ i, U (ν i) (r.1 (I (.inl i))) (c.1 (I (.inl i)))) *
      Γ (j, ν) (fun o => r.1 (I (.inr o)), r.2) (fun o => c.1 (I (.inr o)), c.2))
    fun _ _ => by funext j r c; simp [mul_add, Finset.sum_add_distrib]

theorem smallFactors_apply (I : Fin N ⊕ Fin ρ' ≃ Fin ρ) (U : Fam M S S) (Γ : Positioned ρ' (J × (Fin N → M)) S R C) (j : J)
    (r : (Fin ρ → S) × R) (c : (Fin ρ → S) × C) :
    smallFactors I U Γ j r c = ∑ ν : Fin N → M, (∏ i, U (ν i) (r.1 (I (.inl i))) (c.1 (I (.inl i)))) *
      Γ (j, ν) (fun o => r.1 (I (.inr o)), r.2) (fun o => c.1 (I (.inr o)), c.2) := rfl

variable [Fintype S]

/-- If the maps at the positions `I` have their images in the span of `U`, then the result lies in the image of
`U_I`. -/
theorem act_eq_smallFactors (I : Fin N ⊕ Fin ρ' ≃ Fin ρ) (U : Fam M S S) (T : Positioned ρ J S R C) (P : Fin ρ → Op S)
    (secret : Fin N → Fam M S S) (h : ∀ i x y, P (I (.inl i)) x y = ∑ ν, U ν x.1 y.1 * secret i ν x.2 y.2) :
    ∃ Γ, act T (tensor P) = smallFactors I U Γ := by
  refine ⟨fun k r c => ∑ p : (Fin ρ → S) × (Fin ρ → S), (∏ i, secret i (k.2 i) (p.1 (I (.inl i))) (p.2 (I (.inl i)))) *
    (∏ o, P (I (.inr o)) (r.1 o, p.1 (I (.inr o))) (c.1 o, p.2 (I (.inr o)))) * T k.1 (p.2, r.2) (p.1, c.2), ?_⟩
  funext j r c
  simp only [act_apply, smallFactors_apply, Finset.mul_sum, tensor]
  refine (Finset.sum_congr rfl fun p _ => ?_).trans Finset.sum_comm
  rw [← I.prod_comp, Fintype.prod_sum_type]
  simp only [h, Fintype.prod_sum, Finset.sum_mul, Finset.prod_mul_distrib, mul_assoc]

theorem exists_positions (total : N + ρ' = ρ) {A : Finset (Fin ρ)} (few : A.card ≤ ρ') :
    ∃ I : Fin N ⊕ Fin ρ' ≃ Fin ρ, ∀ i, I (.inl i) ∉ A := by
  obtain ⟨B, outside, card⟩ := Finset.exists_subset_card_eq (s := Aᶜ) (n := N)
    (by rw [Finset.card_compl, Fintype.card_fin]; omega)
  have inner : Fin N ≃ {t // t ∈ B} := Fintype.equivOfCardEq (by simp [card])
  have outer : Fin ρ' ≃ {t // ¬t ∈ B} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl, ← Fintype.card_congr inner]
    simp only [Fintype.card_fin]
    omega)
  exact ⟨(inner.sumCongr outer).trans (Equiv.sumCompl (· ∈ B)), fun i => Finset.mem_compl.1 (outside (inner i).2)⟩

/-! ## The two kinds of terms together -/

variable [Fintype J] [Fintype R] [Fintype C]

/-- `T = ∑ I, U_I(Γ I) + F` with thin noise `F`. -/
def Splits (N ρ' : ℕ) (U : Fam M S S) (ε : ℝ) (T : Positioned ρ J S R C) : Prop :=
  ∃ (Γ : (Fin N ⊕ Fin ρ' ≃ Fin ρ) → Positioned ρ' (J × (Fin N → M)) S R C) (F : Positioned ρ J S R C),
    Thin ε F ∧ T = ∑ I, smallFactors I U (Γ I) + F

namespace Splits
variable {U : Fam M S S} {ε ε' : ℝ} {T T' : Positioned ρ J S R C}

theorem of_thin (h : Thin ε T) : Splits N ρ' U ε T := ⟨fun _ => 0, T, h, by simp⟩

theorem single (hε : 0 ≤ ε) (I : Fin N ⊕ Fin ρ' ≃ Fin ρ) (Γ : Positioned ρ' (J × (Fin N → M)) S R C) :
    Splits N ρ' U ε (smallFactors I U Γ) := by
  classical
  refine ⟨fun I' => if I' = I then Γ else 0, 0, .zero hε, ?_⟩
  rw [Finset.sum_eq_single I (fun _ _ ne => by simp [ne]) (by simp)]
  simp

theorem mono (h : Splits N ρ' U ε T) (le : ε ≤ ε') : Splits N ρ' U ε' T :=
  let ⟨Γ, F, hF, h⟩ := h
  ⟨Γ, F, hF.mono le, h⟩

theorem add (h : Splits N ρ' U ε T) (h' : Splits N ρ' U ε' T') : Splits N ρ' U (ε + ε') (T + T') := by
  obtain ⟨Γ, F, hF, rfl⟩ := h
  obtain ⟨Γ', F', hF', rfl⟩ := h'
  refine ⟨fun I => Γ I + Γ' I, _, hF.add hF', ?_⟩
  simp only [map_add, Finset.sum_add_distrib]
  exact add_add_add_comm ..

theorem smul (hε : 0 ≤ ε) (h : Splits N ρ' U ε T) (b : F2) : Splits N ρ' U ε (b • T) := by
  obtain rfl | rfl := F2.eq_zero_or_one b
  · rw [zero_smul]
    exact of_thin (.zero hε)
  · rwa [one_smul]

theorem sum [Fintype ι] {T : ι → Positioned ρ J S R C} (h : ∀ i, Splits N ρ' U ε (T i)) :
    Splits N ρ' U (Fintype.card ι * ε) (∑ i, T i) := by
  classical
  suffices ∀ s : Finset ι, Splits N ρ' U (∑ _i ∈ s, ε) (∑ i ∈ s, T i) by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact of_thin (.zero le_rfl)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a).add ih

end Splits

/-- **Step 4.** A tensor product of pads turns a separated family into small Kronecker factors plus thin noise. -/
theorem splits_act [Fintype Y] [Fintype Y'] (total : N + ρ' = ρ)
    (tall : Fintype.card (Fin ρ → S) * Fintype.card Y ≤ Fintype.card R) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) [Fintype ι]
    (A : Fam ι (J × (Fin ρ → S)) Y') (V : Fam ι R ((Fin ρ → S) × Y)) {U : Fam M S S} {P : Fin ρ → Op S}
    (pads : ∀ t, Rewritten U (ε * Fintype.card (S × S)) (P t)) :
    Splits N ρ' U (2 ^ ρ * (ε ^ ρ' * Fintype.card ι)) (act (separated A V) (tensor P)) := by
  classical
  unfold Rewritten at pads
  choose secret E narrow eq using pads
  let term (B : Finset (Fin ρ)) (t : Fin ρ) : Op S := fun x y =>
    if t ∈ B then E t x y else ∑ ν, U ν x.1 y.1 * secret t ν x.2 y.2
  have expansion : tensor P = ∑ B, tensor (term B) := by
    funext r c
    simp only [Finset.sum_apply, tensor, eq, add_comm _ (E _ _ _)]
    exact prod_add_eq_sum _ _
  rw [expansion, map_sum]
  refine (Splits.sum (ε := ε ^ ρ' * Fintype.card ι) fun B => ?_).mono (by simp)
  obtain few | many := le_total B.card ρ'
  · obtain ⟨I, hI⟩ := exists_positions total few
    obtain ⟨Γ, hΓ⟩ := act_eq_smallFactors I U (separated A V) (term B) (fun i => secret (I (.inl i)))
      fun i _ _ => ite_eq_right (hI i)
    rw [hΓ]
    exact .single (by positivity) I Γ
  · have each (t : Fin ρ) : Narrow (if t ∈ B then ε else 1) (term B t) := by
      by_cases ht : t ∈ B
      · rw [ite_eq_left ht]
        exact (narrow t).congr fun _ _ => ite_eq_left ht
      · rw [ite_eq_right ht]
        exact RankLE.of_rank_le (Matrix.rank_le_card_height _) (one_mul _).ge
    refine .of_thin (thin_act A V (by positivity) ((narrow_tensor each).mono ?_) tall)
    rw [Fintype.prod_ite_mem, Finset.prod_const]
    exact pow_le_pow_of_le_one h0 h1 many

end Shortening

end BeyondAlekhnovich
