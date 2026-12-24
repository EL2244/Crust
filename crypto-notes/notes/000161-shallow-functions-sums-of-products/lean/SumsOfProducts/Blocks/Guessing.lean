import SumsOfProducts.Blocks.Rewriting
import SumsOfProducts.Degrees.Spaces

/-!
# Summing over the values of a short vector (Lemma 14.2)

The algebra is now that of all functions from the inputs `Ω` to a finite field. Every function of a vector is a
polynomial in it. So the vector can be written out in bits, and one can sum over its values: a player who sees the
vector checks the value, and another player uses it.
-/

noncomputable section

namespace SumsOfProducts.Blocks

open Degrees
open scoped Pointwise

variable {k Ω ι : Type} [Field k] {x : ι → Ω → k} {f : Ω → k}

/-- Lemma 14.2(a). A polynomial in `x` is determined by the value of `x`. -/
theorem mem_alg_iff : f ∈ alg k x ↔ ∃ p : MvPolynomial ι k, (fun ω => p.eval fun i => x i ω) = f := by
  have value (p : MvPolynomial ι k) : p.aeval x = fun ω => p.eval fun i => x i ω :=
    funext fun ω => MvPolynomial.comp_aeval_apply x (Pi.evalAlgHom k (fun _ => k) ω) p
  simp only [alg, Subalgebra.mem_toSubmodule, Algebra.adjoin_range_eq_range_aeval, AlgHom.mem_range, value]

variable [Fintype k] [Fintype ι]

/-- Lemma 14.2(a). Every function of `x` is a polynomial in it. -/
theorem comp_mem_alg (x : ι → Ω → k) (φ : (ι → k) → k) : (fun ω => φ fun i => x i ω) ∈ alg k x := by
  obtain ⟨p, -, rfl⟩ := (MvPolynomial.map_restrict_dom_evalₗ k ι).ge (Submodule.mem_top (x := φ))
  exact mem_alg_iff.2 ⟨p, rfl⟩

variable {bits : ℕ}

/-- Lemma 14.2(b). Someone who knows `x` can supply it, at the cost of its length in bits. -/
theorem guess (hk : Fintype.card k = 2 ^ bits) {𝔄 : Subalgebra k (Ω → k)} (hx : ∀ i, x i ∈ 𝔄)
    (U : Submodule k (Ω → k)) :
    {f | f ∈ U * alg k x} ⇝[bits * Fintype.card ι] (𝔄 : Set (Ω → k)) * (U : Set (Ω → k)) := by
  classical
  intro f (hf : f ∈ U * alg k x)
  obtain ⟨u, mem, value⟩ : ∃ u : (ι → k) → Ω → k, (∀ ξ, u ξ ∈ U) ∧ ∀ ω, f ω = u (fun i => x i ω) ω := by
    refine Submodule.mul_induction_on hf (fun u hu g hg => ?_) ?_
    · obtain ⟨p, rfl⟩ := mem_alg_iff.1 hg
      exact ⟨fun ξ => p.eval ξ • u, fun ξ => U.smul_mem _ hu, fun ω => mul_comm (u ω) _⟩
    · rintro f g ⟨u, mem, hf⟩ ⟨u', mem', hg⟩
      exact ⟨u + u', fun ξ => U.add_mem (mem ξ) (mem' ξ), fun ω => congrArg₂ (· + ·) (hf ω) (hg ω)⟩
  obtain rfl : f = ∑ ξ, (fun ω => if (fun i => x i ω) = ξ then (1 : k) else 0) * u ξ := funext fun ω => by simp [value]
  refine sum_mem_sumsOf (by simp [hk, pow_mul]) fun ξ _ => ⟨_, ?_, _, mem ξ, rfl⟩
  exact alg_le_subalgebra hx (comp_mem_alg x fun ξ' => if ξ' = ξ then 1 else 0)

/-- Lemma 14.2(c). A vector can be written out in bits. -/
theorem exists_bits (hk : Fintype.card k = 2 ^ bits) {V : ℕ} (hV : bits * Fintype.card ι ≤ V) (x : ι → Ω → k) :
    ∃ w : Fin V → Ω → k, (∀ j, IsIdempotentElem (w j)) ∧ (∀ j, w j ∈ alg k x) ∧ ∀ i, x i ∈ alg k w := by
  classical
  obtain ⟨code⟩ : Nonempty ((ι → k) ↪ (Fin V → Bool)) := Function.Embedding.nonempty_of_card_le <| by
    rw [Fintype.card_fun, Fintype.card_fun, hk, ← pow_mul, Fintype.card_bool, Fintype.card_fin]
    exact Nat.pow_le_pow_right Nat.two_pos hV
  let encode (ξ : ι → k) (j : Fin V) : k := if code ξ j then 1 else 0
  have injective : Function.Injective encode := fun ξ ξ' e => code.injective <| funext fun j => by
    have same : (if code ξ j then (1 : k) else 0) = if code ξ' j then 1 else 0 := congrFun e j
    revert same
    cases code ξ j <;> cases code ξ' j <;> simp
  obtain ⟨decode, inverse⟩ := injective.hasLeftInverse
  refine ⟨fun j ω => encode (fun i => x i ω) j, fun j => funext fun ω => ?_,
    fun j => comp_mem_alg x fun ξ => encode ξ j, fun i => ?_⟩
  · simp only [Pi.mul_apply, encode]
    split_ifs <;> simp
  · have decoded : (fun ω => decode (encode fun i => x i ω) i) = x i := funext fun ω => congrFun (inverse _) i
    rw [← decoded]
    exact comp_mem_alg (fun j ω => encode (fun i => x i ω) j) fun η => decode η i

end SumsOfProducts.Blocks
