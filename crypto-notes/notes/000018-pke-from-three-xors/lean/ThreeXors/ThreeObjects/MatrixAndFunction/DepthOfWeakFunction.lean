import ThreeXors.ThreeObjects.MatrixAndFunction.LocalAndComposedGenerators

/-! # The weak pseudorandom function and its depth

The construction in the proof of Theorem 17.2(b). The function `lookupPrf` computes one output of a sum of ν composed
generators. Its key consists of their seeds, and an evaluation point says which bits to look up and which predicates to
apply. The pointers are written as indicator vectors, so that a lookup is an inner product and the multiplicative depth
is only three more than that of Φ (`hasTower_lookupPrf`). -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace Pke.LocalGenerators
open Finset Notions Pke.Keys Pke.Split

/-- The inner product of two lists of affine functions has multiplicative depth 1. -/
theorem hasTower_inner_product {α ι : Type} [Bits α] [Fintype ι] {u v : ι → α → F2} (hu : ∀ i, IsAffine (u i))
    (hv : ∀ i, IsAffine (v i)) :
    HasTower (fun x => ∑ i, u i x * v i x) 1 (2 * Fintype.card ι + 1) := by
  let U : ℕ → (ι ⊕ ι) ⊕ Unit → α → F2
    | 0 => Sum.elim (Sum.elim u v) fun _ _ => 0
    | _ + 1 => fun _ x => ∑ i, u i x * v i x
  refine ⟨(ι ⊕ ι) ⊕ Unit, inferInstance, U, .inr (), by simp [two_mul], ⟨?_, fun e w => ?_⟩, rfl⟩
  · rintro ((i | i) | i)
    exacts [hu i, hv i, IsAffine.const (0 : F2)]
  · cases e with
    | zero =>
      have := sum_mem fun i (_ : i ∈ (univ : Finset ι)) => mul_mem_quad (u := U 0)
        (subset_affSpan ⟨.inl (.inl i), rfl⟩) (subset_affSpan ⟨.inl (.inr i), rfl⟩)
      convert this using 1
      funext x
      simp [U, Finset.sum_apply]
    | succ e => exact mem_quad (subset_affSpan ⟨w, rfl⟩)

variable {K La b ν κ π : ℕ}

/-- The weak pseudorandom function of Theorem 17.2(b). The key k holds ν seeds of 2^b bits, laid out by e₁. For each
seed, the evaluation point x holds K vectors of 2^b bits and a function index, laid out by e₂. Apply Φ to the function
index and the inner products of the vectors with the seed, and add up the ν results. -/
def lookupPrf (Φ : V La → V K → F2) (e₁ : Fin ν × V b ≃ Fin κ) (e₂ : Fin ν × (Fin K × V b ⊕ Fin La) ≃ Fin π) (k : V κ)
    (x : V π) : F2 :=
  ∑ i, Φ (fun l => x (e₂ (i, .inr l))) fun a => ∑ c, x (e₂ (i, .inl (a, c))) * k (e₁ (i, c))

/-- The depth and width of the weak pseudorandom function. The inner products take one level, and substituting them into
Φ and Φ into the sum takes one level each. -/
theorem hasTower_lookupPrf {Φ : V La → V K → F2} {D Sz : ℕ} (hΦ : HasTower (fun z : V La × V K => Φ z.1 z.2) D Sz)
    (e₁ : Fin ν × V b ≃ Fin κ) (e₂ : Fin ν × (Fin K × V b ⊕ Fin La) ≃ Fin π) :
    HasTower (fun p : V κ × V π => lookupPrf Φ e₁ e₂ p.1 p.2) (D + 3) (ν * ((La + K) * (2 * 2 ^ b + 1) + Sz) + 1) := by
  have index (i : Fin ν) : HasTowers (fun (p : V κ × V π) l => p.2 (e₂ (i, .inr l))) 1 (2 * 2 ^ b + 1) :=
    IsAffine.hasTowers (by fun_prop) (by omega)
  have lookups (i : Fin ν) :
      HasTowers (fun (p : V κ × V π) a => ∑ c, p.2 (e₂ (i, .inl (a, c))) * p.1 (e₁ (i, c))) 1 (2 * 2 ^ b + 1) :=
    fun j => (hasTower_inner_product (u := fun c (p : V κ × V π) => p.2 (e₂ (i, .inl (j.1, c))))
      (v := fun c p => p.1 (e₁ (i, c))) (fun c => by fun_prop) fun c => by fun_prop).mono le_rfl (by simp)
  have copies : HasTowers (fun (p : V κ × V π) i =>
        Φ (fun l => p.2 (e₂ (i, .inr l))) fun a => ∑ c, p.2 (e₂ (i, .inl (a, c))) * p.1 (e₁ (i, c)))
      (D + 2) ((La + K) * (2 * 2 ^ b + 1) + Sz) :=
    fun j => (hΦ.subst ((index j.1).prodMk (lookups j.1))).mono (by omega) (by simp)
  have sum : HasTower (fun y : V ν => ∑ i, y i) 0 1 := IsAffine.hasTower (by fun_prop)
  exact (sum.subst copies).mono (by omega) (by simp)

end Pke.LocalGenerators
