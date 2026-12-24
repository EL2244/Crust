import Shared.Complexity.Bits.Degree

/-!
# Lowering the degree (Lemma 13.5)

For every set `S` of variables, the monomial `u_S` times a fixed vector `ξ` is encrypted with a one-time pad:
`Φ S = P S + u_S ξ`, and `Φ ∅ = ξ`. Then a monomial of any degree, times the `ρ`-th tensor power of `ξ`, is a
combination of products of ciphertexts, with coefficients of degree only `ρ`, plus a combination of products of pads.

This file proves the identity for one entry of the tensor. The factors are numbered by `Pos`, and `Φ t S` is the entry
of the ciphertext `Φ S` that is used in factor `t`. Sets take the place of the paper's words, since `u ^ 2 = u`.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity

namespace Shortening
variable {α ι Pos : Type} [DecidableEq ι] [Fintype Pos] [DecidableEq Pos]

/-- Multiplying out a product of sums of two terms. -/
theorem prod_add_eq_sum (f g : Pos → F2) : ∏ t, (f t + g t) = ∑ A : Finset Pos, ∏ t, if t ∈ A then f t else g t := by
  rw [Fintype.prod_add]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.prod_ite]
  exact congrArg₂ (fun A B : Finset Pos => (∏ t ∈ A, f t) * ∏ t ∈ B, g t) (by ext; simp) (by ext; simp)

/-- The one-time pad inside the ciphertext `Φ S`. -/
def padOf (u : ι → F2) (Φ : Finset ι → F2) (S : Finset ι) : F2 := Φ S + monom S u * Φ ∅

/-- Identity (13.1): in this combination of two ciphertexts the messages cancel. -/
theorem messages_cancel (u : ι → F2) (Φ : Finset ι → F2) (S : Finset ι) (i : ι) :
    u i * padOf u Φ S + padOf u Φ (insert i S) = u i * Φ S + Φ (insert i S) := by
  have : monom (insert i S) u = u i * monom S u := by rw [Finset.insert_eq, monom_union]; simp [monom]
  simp only [padOf, this]
  linear_combination F2.module_add_self (u i * monom S u * Φ ∅)

/-- The product of one such combination for each factor, multiplied out. In the term for `A`, the variable `e t` stays
in the monomial if `t ∈ A`, and otherwise moves into the ciphertext in factor `t`. -/
theorem expand (u : ι → F2) (Ψ : Pos → Finset ι → F2) (e : Pos ↪ ι) (R : Finset ι) (τ : Pos → Finset ι) :
    monom R u * ∏ t, (u (e t) * Ψ t (τ t) + Ψ t (insert (e t) (τ t))) =
      ∑ A : Finset Pos, monom (R ∪ A.map e) u * ∏ t, Ψ t (if t ∈ A then τ t else insert (e t) (τ t)) := by
  rw [prod_add_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  have : monom (A.map e) u = ∏ t, if t ∈ A then u (e t) else 1 := by rw [monom, Finset.prod_map, Fintype.prod_ite_mem]
  rw [monom_union, mul_assoc, this, ← Finset.prod_mul_distrib]
  exact congrArg _ (Finset.prod_congr rfl fun t _ => by by_cases h : t ∈ A <;> simp [h])

variable [Fintype ι] {f g : (ι → F2) → (Pos → Finset ι → F2) → F2}

/-- `f` is a combination of products of ciphertexts, with coefficients of low degree, and of products of pads. -/
def Lowered (f : (ι → F2) → (Pos → Finset ι → F2) → F2) : Prop :=
  ∃ c q : (Pos → Finset ι) → (ι → F2) → F2, (∀ τ, DegLE (c τ) (Fintype.card Pos)) ∧
    ∀ u Φ, f u Φ = ∑ τ, c τ u * ∏ t, Φ t (τ t) + ∑ τ, q τ u * ∏ t, padOf u (Φ t) (τ t)

theorem Lowered.ciphertexts {c : (ι → F2) → F2} (h : DegLE c (Fintype.card Pos)) (τ : Pos → Finset ι) :
    Lowered fun u Φ => c u * ∏ t, Φ t (τ t) := by
  refine ⟨fun σ u => if σ = τ then c u else 0, 0, fun σ => ?_, by simp⟩
  by_cases e : σ = τ
  · exact h.congr fun _ => ite_eq_left e
  · exact (DegLE.const 0).congr fun _ => ite_eq_right e

theorem Lowered.pads (q : (ι → F2) → F2) (τ : Pos → Finset ι) : Lowered fun u Φ => q u * ∏ t, padOf u (Φ t) (τ t) :=
  ⟨fun _ _ => 0, fun σ u => if σ = τ then q u else 0, fun _ => .const 0, by simp⟩

omit [DecidableEq ι] in
theorem Lowered.congr (h : Lowered f) (e : ∀ u Φ, g u Φ = f u Φ) : Lowered g := funext₂ e ▸ h

omit [DecidableEq ι] in
theorem Lowered.add (h : Lowered f) (h' : Lowered g) : Lowered fun u Φ => f u Φ + g u Φ := by
  obtain ⟨c, q, hc, h⟩ := h
  obtain ⟨c', q', hc', h'⟩ := h'
  refine ⟨c + c', q + q', fun τ => (hc τ).add (hc' τ), fun u Φ => ?_⟩
  simp only [h, h', Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

omit [DecidableEq ι] in
theorem Lowered.sum (s : Finset α) {f : α → (ι → F2) → (Pos → Finset ι → F2) → F2} (h : ∀ a ∈ s, Lowered (f a)) :
    Lowered fun u Φ => ∑ a ∈ s, f a u Φ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ _ => 0, 0, fun _ => .const 0, by simp⟩
  | insert a s ha ih =>
    exact ((h a (by simp)).add (ih fun b hb => h b (by simp [hb]))).congr fun _ _ => Finset.sum_insert ha

/-- **Lemma 13.5.** As long as the monomial has more variables than there are factors, move one variable into each
factor. The product of the combinations (13.1) is a sum of products of pads, and all of its other terms have shorter
monomials. -/
theorem lowered_monomial (S : Finset ι) : ∀ τ : Pos → Finset ι, Lowered fun u Φ => monom S u * ∏ t, Φ t (τ t) := by
  induction S using Finset.strongInduction with | H S ih => ?_
  intro τ
  by_cases small : S.card ≤ Fintype.card Pos
  · exact .ciphertexts (degLE_monom small) τ
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset (α := Pos) (s := S) (by omega)
  have inside (A : Finset Pos) : A.map e ⊆ S := fun i hi => by
    obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 hi
    exact he ⟨t, rfl⟩
  let R := S \ Finset.univ.map e
  let moved (A : Finset Pos) (t : Pos) := if t ∈ A then τ t else insert (e t) (τ t)
  have whole : R ∪ Finset.univ.map e = S := Finset.sdiff_union_of_subset (inside _)
  have shorter (A : Finset Pos) (hA : A ≠ Finset.univ) : R ∪ A.map e ⊂ S := by
    refine ⟨Finset.union_subset Finset.sdiff_subset (inside A), fun h => hA (Finset.eq_univ_of_forall fun t => ?_)⟩
    simpa [R] using h (he ⟨t, rfl⟩)
  refine ((Lowered.sum Finset.univ fun A _ => Lowered.pads (monom (R ∪ Finset.map e A)) (moved A)).add
    (Lowered.sum (Finset.univ.erase Finset.univ) fun A hA =>
      ih _ (shorter A (Finset.mem_erase.1 hA).1) (moved A))).congr fun u Φ => ?_
  have pads := expand u (fun t => padOf u (Φ t)) e R τ
  simp only [messages_cancel] at pads
  simp only [moved]
  rw [← pads, expand, ← Finset.add_sum_erase _ _ (Finset.mem_univ Finset.univ), add_assoc, F2.module_add_self, whole]
  simp

end Shortening

end BeyondAlekhnovich
