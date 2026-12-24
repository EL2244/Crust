import SumsOfProducts.Blocks.Classes

/-!
# Adding a factor's bits to a digest (Step 1 of Lemma 14.4)

The current factor depends on some bits on each forehead. By Lemma 13.6 these bits can be added to a vector that is
already there, at the cost of one scalar. What was a polynomial in the old vector keeps its degree, and the current
factor becomes a polynomial of large degree in the new one.
-/

noncomputable section

namespace SumsOfProducts.Blocks.Batch

open Degrees
open scoped Pointwise

variable {k R P : Type} [Field k] [CommRing R] [Algebra k R]

theorem mem_of_eq {U U' : Submodule k R} {u : R} (h : u ∈ U) (e : U = U') : u ∈ U' := e ▸ h

variable [Fintype k] {B : Batch k R P} {S : Finset P} {v : P} {s j : ℕ} {Z : Submodule k R} {deg deg' : P → ℕ}

theorem mul_length_le (B : Batch k R P) (a : ℕ) : 2 ^ (a * B.ℓ) * B.V ≤ 2 ^ ((a + 1) * B.ℓ) :=
  (Nat.mul_le_mul_left _ B.fits.length_le).trans_eq (by ring)

/-- The digests after `μ w` has been added to `α v`. -/
def Digests.shifted [DecidableEq P] (M : B.Digests S) {w : Fin B.V → R} (hw : OnForehead B.C S v w) (μ : k) :
    B.Digests S where
  α u := if u = v then M.α v + μ • w else M.α u
  d := M.d
  α_on u := by
    split_ifs with e
    exacts [e ▸ (M.α_on v).add_smul hw μ, M.α_on u]
  d_on := M.d_on

variable [DecidableEq k] [CharP k 2]

/-- The bits on the forehead of a member `b` of the team go into the vector `β` of the terms that `b` has taken. -/
theorem load_member {S' : Finset P} {b : P} {e : ℕ} {w : Fin B.V → R} (he : e < 2 ^ (4 * B.ℓ))
    (hw : OnForehead B.C S' b w) (bits : ∀ i, IsIdempotentElem (w i)) :
    B.state S s (Z * alg k w) j deg * taken B.C B.V S' b e ⇝[fieldBits B.ℓ]
      {f | ∃ β : Fin B.V → R, OnForehead B.C S' b β ∧
        f ∈ B.state S s (Z * aff k β ^ 2 ^ rounds B.ℓ) j deg * {t | t ∈ (B.C b).toSubmodule * aff k β ^ e}} := by
  rintro _ ⟨_, ⟨M, u, hu, u', hu', rfl⟩, t, ⟨β, hβ, ht⟩, rfl⟩
  have pull (U : Submodule k R) : M.current (Z * U) j deg = M.current Z j deg * U := by
    simp only [Digests.current]
    ring
  obtain ⟨f, f', mem, mem', sum⟩ := merge_vectors bits B.fits.length_pos he
    (B.lt_card ((B.mul_length_le 4).trans (Nat.pow_le_pow_right Nat.two_pos (by omega)))) ht (mem_of_eq hu (pull _))
  have expand : u * u' * t = ∑ μ : kˣ, f' μ * u' * f μ := by
    rw [show u * u' * t = t * u * u' by ring, ← sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  show u * u' * t ∈ _
  rw [expand]
  refine sum_mem_sumsOf B.card_units_le fun μ _ =>
    ⟨β + (μ : k) • w, hβ.add_smul hw μ, _, ⟨M, f' μ, ?_, u', hu', rfl⟩, f μ, mem μ, rfl⟩
  rw [pull]
  exact mul_le_mul_right (aff_pow_mono (B.mul_length_le 4)) (M.current Z j deg) (mem' μ μ.ne_zero)

variable [DecidableEq P]

/-- The bits on the forehead of one player `v` of the batch go into `α v`. -/
theorem load_one {w : Fin B.V → R} (hv : v ∈ B.G) (hs : s < 2 ^ B.ℓ) (hw : OnForehead B.C S v w)
    (bits : ∀ i, IsIdempotentElem (w i)) (same : ∀ u ≠ v, deg' u = deg u) (before : deg v = 0)
    (after : deg' v = 2 ^ (8 * B.ℓ)) : B.state S s (Z * alg k w) j deg ⇝[fieldBits B.ℓ] B.state S s Z j deg' := by
  rintro _ ⟨M, u, hu, u', hu', rfl⟩
  obtain ⟨others, unchanged, old, new⟩ : ∃ others : (P → ℕ) → Submodule k R, others deg' = others deg ∧
      (∀ deg, M.ofDegrees deg = aff k (M.α v) ^ deg v * others deg) ∧
      ∀ μ deg, (M.shifted hw μ).ofDegrees deg = aff k (M.α v + μ • w) ^ deg v * others deg := by
    refine ⟨fun deg => ∏ u ∈ B.G.erase v, aff k (M.α u) ^ deg u,
      Finset.prod_congr rfl fun u hu => by rw [same u (Finset.ne_of_mem_erase hu)],
      fun deg => (Finset.mul_prod_erase B.G (fun u => aff k (M.α u) ^ deg u) hv).symm, fun μ deg => ?_⟩
    rw [Digests.ofDegrees, ← Finset.mul_prod_erase _ _ hv]
    exact congrArg₂ (· * ·) (congrArg (aff k · ^ deg v) (ite_eq_left rfl))
      (Finset.prod_congr rfl fun u hu => congrArg (aff k · ^ deg u) (ite_eq_right (Finset.ne_of_mem_erase hu)))
  have masks (μ : k) (j : ℕ) : (M.shifted hw μ).masks j = M.masks j := rfl
  have below : s * lowDegree B.ℓ < 2 ^ (7 * B.ℓ) :=
    (Nat.mul_lt_mul_of_lt_of_le hs B.fits.low_le (Nat.two_pow_pos _)).trans_eq (by ring)
  obtain ⟨f, f', mem, mem', sum⟩ := merge_vectors (v := M.α v)
    (U := (knownTo B.C B.G).toSubmodule * others (fun _ => s * lowDegree B.ℓ) *
      aff k (M.masks 0) ^ (s * (teamSize B.ℓ * maskDegree B.ℓ)))
    (U' := Z * others deg * aff k (M.masks j) ^ ((teamSize B.ℓ - j) * maskDegree B.ℓ))
    bits B.fits.length_pos below (B.lt_card (B.mul_length_le 7))
    (mem_of_eq hu' (by rw [Digests.store, old]; ring))
    (mem_of_eq hu (by rw [Digests.current, old, before, pow_zero]; ring))
  rw [mul_comm u, ← sum]
  refine sum_mem_sumsOf B.card_units_le fun μ _ => ⟨M.shifted hw μ, f' μ, ?_, f μ, ?_, mul_comm _ _⟩
  · refine mem_of_eq (mul_le_mul_right (α := Submodule k R)
      (aff_pow_mono (e' := 2 ^ (8 * B.ℓ)) (B.mul_length_le 7)) _ (mem' μ μ.ne_zero)) ?_
    rw [Digests.current, new, masks, after, unchanged]
    ring
  · exact mem_of_eq (mem μ) (by rw [Digests.store, new, masks]; ring)

/-- The bits of the players `G'` go into their digests, one player after the other. -/
theorem load_all {w : P → Fin B.V → R} (hs : s < 2 ^ B.ℓ) (hw : ∀ v, OnForehead B.C S v (w v))
    (bits : ∀ v i, IsIdempotentElem (w v i)) (G' : Finset P) (hG : G' ⊆ B.G) :
    B.state S s (Z * ∏ v ∈ G', alg k (w v)) j (fun v => if v ∈ G' then 0 else 2 ^ (8 * B.ℓ))
      ⇝[G'.card * fieldBits B.ℓ] B.state S s Z j (fun _ => 2 ^ (8 * B.ℓ)) := by
  induction G' using Finset.induction_on with
  | empty => exact .of_subset (state_mono (by rw [Finset.prod_empty, mul_one]) (by simp))
  | insert v G' hv ih =>
    rw [Finset.insert_subset_iff] at hG
    rw [Finset.prod_insert hv, mul_comm (alg k (w v)), ← mul_assoc, Finset.card_insert_of_notMem hv,
      Nat.succ_mul G'.card, add_comm]
    exact (load_one hG.1 hs (hw v) (bits v) (fun u ne => by simp [ne]) (by simp) (by simp [hv])).trans (ih hG.2)

end SumsOfProducts.Blocks.Batch
