import SumsOfProducts.Referee.Good
import SumsOfProducts.Referee.Derivatives

/-!
# Step 2 of Lemma 7.3: more derivatives

Suppose that `u` times every derivative of `v` of order at most `|T| - κ` is good. Then so is `μ = u * ∂^T v`. Moving a
set `c` of the derivatives from `v` to `u` changes `μ` only by terms of lower order, and those whose order is not low
enough cancel in a sum over a family of sets `c`. Families that are far apart give the matrix that Step 1 asks for.

The paper draws the families at random. Here `κ` and their number are constants, so there is room to write them down:
they are the supports of the words of a Hadamard code, with a separate set of variables for each family.
-/

noncomputable section

namespace SumsOfProducts.Referee

open Finset

variable {Ω J : Type} {q n κ d : ℕ} {T : Finset (Fin q)}

/-- The sets `c a χ` with `χ ≠ 0` form the family `a`. -/
structure AreFamilies (T : Finset (Fin q)) (c : Fin n → (Fin κ → 𝔽₂) → Finset (Fin q)) : Prop where
  subset : ∀ a χ, c a χ ⊆ T
  zero : ∀ a, c a 0 = ∅
  far : ∀ a χ a' χ', χ' ≠ 0 → (a = a' → χ ≠ χ') → κ ≤ #(c a' χ' \ c a χ)
  even : ∀ a A, #A < κ → ∑ χ, (if A ⊆ c a χ then 1 else 0 : 𝔽₂) = 0

theorem exists_separating {χ χ' : Fin κ → 𝔽₂} (nonzero : χ' ≠ 0) (ne : χ ≠ χ') : ∃ ψ, ψ ⬝ᵥ χ' = 1 ∧ ψ ⬝ᵥ χ ≠ 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 nonzero
  obtain ⟨j, hj⟩ := Function.ne_iff.1 ne
  have plane : ∀ p p' r r' : 𝔽₂, p' ≠ 0 → r ≠ r' → ∃ α β, α * p' + β * r' = 1 ∧ α * p + β * r ≠ 1 := by decide
  obtain ⟨α, β, h⟩ := plane (χ i) _ _ _ hi hj
  exact ⟨Pi.single i α + Pi.single j β, by simpa only [add_dotProduct, single_dotProduct] using h⟩

theorem exists_families (room : n * (2 ^ κ * κ) ≤ #T) : ∃ c : Fin n → (Fin κ → 𝔽₂) → _, AreFamilies T c := by
  obtain ⟨e, inside⟩ :=
    Function.Embedding.exists_of_card_le_finset (α := Fin n × (Fin κ → 𝔽₂) × Fin κ) (s := T) (by simpa using room)
  obtain ⟨c, mem⟩ : ∃ c : Fin n → (Fin κ → 𝔽₂) → Finset (Fin q),
      ∀ a χ i, i ∈ c a χ ↔ ∃ ψ k, ψ ⬝ᵥ χ = 1 ∧ e (a, ψ, k) = i :=
    ⟨fun a χ => {i | ∃ ψ k, ψ ⬝ᵥ χ = 1 ∧ e (a, ψ, k) = i}, fun _ _ _ => mem_filter.trans (and_iff_right (mem_univ _))⟩
  refine ⟨c, fun a χ i hi => ?_, fun a => by ext; simp [mem], fun a χ a' χ' nonzero ne => ?_, fun a A small => ?_⟩
  · obtain ⟨ψ, k, -, rfl⟩ := (mem ..).1 hi
    exact inside ⟨_, rfl⟩
  · obtain ⟨ψ, one, other⟩ : ∃ ψ, ψ ⬝ᵥ χ' = 1 ∧ (a = a' → ψ ⬝ᵥ χ ≠ 1) := by
      by_cases same : a = a'
      · exact (exists_separating nonzero (ne same)).imp fun _ h => ⟨h.1, fun _ => h.2⟩
      · exact (exists_separating nonzero nonzero.symm).imp fun _ h => ⟨h.1, (absurd · same)⟩
    have copies : Function.Injective fun k => e (a', ψ, k) := fun k k' h => by simpa using e.injective h
    refine le_trans (by simp) (card_le_card (s := univ.map ⟨_, copies⟩) fun i hi => ?_)
    obtain ⟨k, -, rfl⟩ := mem_map.1 hi
    refine mem_sdiff.2 ⟨(mem ..).2 ⟨ψ, k, one, rfl⟩, fun h => ?_⟩
    obtain ⟨ψ', k', one', same⟩ := (mem ..).1 h
    cases e.injective same
    exact other rfl one'
  · -- fewer than `κ` linear conditions on `χ` are unchanged by a shift `δ ≠ 0`
    have few : Fintype.card {p // e p ∈ A} < κ := lt_of_le_of_lt (by
      simpa using Fintype.card_le_of_injective (fun p : {p // e p ∈ A} => (⟨e p, p.2⟩ : A))
        fun p p' h => Subtype.ext (e.injective (congrArg Subtype.val h))) small
    obtain ⟨δ, nonzero, kernel⟩ : ∃ δ : Fin κ → 𝔽₂, δ ≠ 0 ∧ ∀ p, e p ∈ A → p.2.1 ⬝ᵥ δ = 0 := by
      obtain ⟨δ, kernel, nonzero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot <|
        (Matrix.of fun p : {p // e p ∈ A} => p.1.2.1).mulVecLin.ker_ne_bot_of_finrank_lt (by simpa using few)
      exact ⟨δ, nonzero, fun p hp => congrFun kernel ⟨p, hp⟩⟩
    have twice (χ : Fin κ → 𝔽₂) : χ + δ + δ = χ := by rw [add_assoc, ZModModule.add_self, add_zero]
    have shift (χ) (h : A ⊆ c a χ) : A ⊆ c a (χ + δ) := fun i hi => by
      obtain ⟨ψ, k, one, rfl⟩ := (mem ..).1 (h hi)
      exact (mem ..).2 ⟨ψ, k, by rw [dotProduct_add, one, kernel _ hi, add_zero], rfl⟩
    refine sum_ninvolution (· + δ) (fun χ => ?_) (fun χ _ => by simpa using nonzero) (fun _ => mem_univ _) twice
    have same : A ⊆ c a (χ + δ) ↔ A ⊆ c a χ := ⟨fun h => by simpa only [twice] using shift _ h, shift χ⟩
    simp only [same, CharTwo.add_self_eq_zero]

namespace Scene

variable {s : Scene Ω J} {u v : Ω → Poly q}

theorem sum_mem_good {ι : Type} {t : Finset ι} {μ : ι → Ω → Poly q} (h : ∀ i ∈ t, μ i ∈ s.good q d) :
    (fun ω => ∑ i ∈ t, μ i ω) ∈ s.good q d :=
  sum_fn t μ ▸ Submodule.sum_mem _ h

section

variable (lower : ∀ T', #T' + κ ≤ #T → (fun ω => u ω * derivs T' (v ω)) ∈ s.good q d)
include lower

/-- If `v` gives up `κ` derivatives that `u` does not receive, the Leibniz rule leaves only terms of low order. -/
theorem far_mem_good {c c' : Finset (Fin q)} (hc : c ⊆ T) (hc' : c' ⊆ T) (far : κ ≤ #(c' \ c)) :
    (fun ω => derivs c (u ω) * derivs (T \ c') (v ω)) ∈ s.good q d := by
  simp only [derivs_mul c, derivs_derivs]
  refine sum_mem_good fun A _ => map_mem_good (derivs A) ?_
  by_cases apart : Disjoint (c \ A) (T \ c')
  · simp only [ite_eq_left apart]
    have fewer : #(c \ A ∪ T \ c') ≤ #(T \ (c' \ c)) := card_le_card (by grind)
    have := card_sdiff_add_card_eq_card (s := c' \ c) (t := T) (sdiff_subset.trans hc')
    exact lower _ (by omega)
  · simp only [ite_eq_right apart, mul_zero]
    exact Submodule.zero_mem _

/-- In the sum over a family and the empty set, the terms of high order cancel. -/
theorem diagonal_mem_good {c : Fin n → (Fin κ → 𝔽₂) → _} (families : AreFamilies T c) (a : Fin n) :
    (fun ω => ∑ χ, derivs (c a χ) (u ω) * derivs (T \ c a χ) (v ω)) ∈ s.good q d := by
  have expand (χ ω) : derivs (c a χ) (u ω) * derivs (T \ c a χ) (v ω) =
      ∑ A ∈ T.powerset, (if A ⊆ c a χ then 1 else 0 : 𝔽₂) • derivs A (u ω * derivs (T \ A) (v ω)) := by
    rw [derivs_mul, ← sum_subset (powerset_mono.2 (families.subset a χ))
      fun A _ out => by rw [ite_eq_right (mt mem_powerset.2 out), zero_smul]]
    refine sum_congr rfl fun A hA => ?_
    rw [ite_eq_left (mem_powerset.1 hA), one_smul, derivs_derivs, ite_eq_left (disjoint_sdiff.mono_left sdiff_subset), union_comm,
      sdiff_union_sdiff_cancel (families.subset a χ) (mem_powerset.1 hA)]
  simp only [expand, sum_comm (t := T.powerset), ← sum_smul]
  refine sum_mem_good fun A hA => ?_
  obtain small | large := lt_or_ge #A κ
  · simp only [families.even a A small, zero_smul]
    exact Submodule.zero_mem _
  · have := card_sdiff_add_card_eq_card (mem_powerset.1 hA)
    exact Submodule.smul_mem _ _ (map_mem_good (derivs A) (lower (T \ A) (by omega)))

end

variable {b : ℕ} (Y : s.Carriers q (2 ^ b))

/-- **Step 2.** The order of the derivatives can be raised by `κ`, at a cost of the factor `4 N` in the degree. -/
theorem more_derivatives (pos : 0 < d) (room : 2 * 2 ^ b * (2 ^ κ * κ) ≤ #T)
    (lower : ∀ j T', #T' + κ ≤ #T → (fun ω => Y.poly j ω * derivs T' (v ω)) ∈ s.good q d) (j : J) :
    (fun ω => Y.poly j ω * derivs T (v ω)) ∈ s.good q (2 ^ (b + 2) * d) := by
  obtain ⟨n, size⟩ : ∃ n, n + 1 = 2 * 2 ^ b := ⟨_, Nat.sub_add_cancel (Nat.mul_pos two_pos b.two_pow_pos)⟩
  obtain ⟨c, families⟩ := exists_families (n := n) (room.trans' (Nat.mul_le_mul_right _ (by omega)))
  have far {a χ a' χ'} (nonzero : χ' ≠ 0) (ne : a = a' → χ ≠ χ') (j) :=
    far_mem_good (lower j) (families.subset a χ) (families.subset a' χ') (families.far a χ a' χ' nonzero ne)
  have degree : (n + 1) * d + 1 ≤ 2 ^ (b + 2) * d := by
    rw [show 2 ^ (b + 2) = 2 * (n + 1) by rw [size]; ring]
    nlinarith
  refine good_mono degree <| good_of_rank_one size Y
    (u := fun a ω => ∑ χ ∈ univ.erase 0, derivs (c a χ) (Y.poly j ω))
    (v := fun a ω => ∑ χ ∈ univ.erase 0, derivs (T \ c a χ) (v ω)) (fun a => ?_) (fun a a' => ?_) fun j' a' => ?_
  · simpa only [LinearMap.sum_apply] using map_mem_coeffsIn (∑ χ ∈ univ.erase 0, derivs (c a χ)) (Y.linear j)
  · obtain rfl | ne := eq_or_ne a a'
    · convert Submodule.add_mem _ (diagonal_mem_good (lower j) families a)
        (sum_mem_good (t := univ.erase 0) fun χ _ => sum_mem_good (t := (univ.erase 0).erase χ) fun χ' h =>
          far (a := a) (a' := a) (ne_of_mem_erase (mem_of_mem_erase h)) (fun _ => (ne_of_mem_erase h).symm) j) using 1
      funext ω
      simp only [ite_true, Pi.add_apply, Pi.mul_apply]
      rw [← sum_erase_add univ _ (mem_univ 0), families.zero, derivs_empty, sdiff_empty, add_right_comm,
        ← sum_add_distrib, sum_mul_sum]
      exact congrArg (· + _) (sum_congr rfl fun χ h => (add_sum_erase _ _ h).symm)
    · simp only [ite_eq_right ne, add_zero, Pi.mul_def, sum_mul_sum]
      exact sum_mem_good fun χ _ => sum_mem_good fun χ' h => far (ne_of_mem_erase h) (absurd · ne) j
  · simp only [Pi.mul_def, mul_sum]
    refine sum_mem_good fun χ' h => ?_
    simpa only [families.zero, derivs_empty] using
      far (a := a') (χ := 0) (a' := a') (ne_of_mem_erase h) (fun _ => (ne_of_mem_erase h).symm) j'

/-- After `q / κ` such steps, the derivatives of bounded order have given all derivatives. -/
theorem all_derivatives (κ_pos : 0 < κ) (pos : 0 < d)
    (bounded : ∀ j T, #T ≤ 2 * 2 ^ b * (2 ^ κ * κ) → (fun ω => Y.poly j ω * derivs T (v ω)) ∈ s.good q d) (j : J)
    (T : Finset (Fin q)) : (fun ω => Y.poly j ω * derivs T (v ω)) ∈ s.good q ((2 ^ (b + 2)) ^ (q / κ) * d) := by
  have steps (n) : ∀ j T, #T ≤ 2 * 2 ^ b * (2 ^ κ * κ) + n * κ →
      (fun ω => Y.poly j ω * derivs T (v ω)) ∈ s.good q ((2 ^ (b + 2)) ^ n * d) := by
    induction n with
    | zero => simpa only [pow_zero, one_mul, zero_mul, add_zero] using bounded
    | succ n ih =>
      intro j T order
      obtain small | large := le_total #T (2 * 2 ^ b * (2 ^ κ * κ))
      · exact good_mono (Nat.le_mul_of_pos_left d (by positivity)) (bounded j T small)
      · rw [Nat.succ_mul n] at order
        rw [pow_succ' _ n, mul_assoc]
        exact more_derivatives Y (by positivity) large (fun j T' fewer => ih j T' (by omega)) j
  have all : #T ≤ q := by simpa using card_le_univ T
  have : κ ≤ 2 * 2 ^ b * (2 ^ κ * κ) := by rw [← mul_assoc]; exact Nat.le_mul_of_pos_left κ (by positivity)
  have := Nat.div_add_mod' q κ
  have := Nat.mod_lt q κ_pos
  exact steps _ j T (by omega)

end Scene

end SumsOfProducts.Referee
