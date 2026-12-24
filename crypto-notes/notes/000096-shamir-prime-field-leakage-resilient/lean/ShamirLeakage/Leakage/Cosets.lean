import ShamirLeakage.Definitions.Leakage
import ShamirLeakage.Background.RandomPoly

/-!
# Shares are a word of a coset, even after some parties are corrupted (Lemma 9.1(b))

The paper conditions on the corrupted shares and drops those parties. We keep all `n` parties: the shares can be drawn
by first drawing a sharing, and then redrawing its uncorrupted coordinates from a coset of a code of smaller dimension.
-/

namespace ShamirLeakage.Resilience

open Finset Polynomial

variable {F : Type} [Field F] [Fintype F] {n t k : ℕ} {z : Fin n → F}

theorem lt_of_validPoints {p : ℕ} [Fact p.Prime] {z : Fin n → ZMod p} (hz : ValidPoints z) : n < p := by
  simpa using Fintype.card_lt_of_injective_not_surjective z hz.1 fun onto => (onto 0).elim hz.2

theorem grsCoset_eq (k : ℕ) (z v y : Fin n → F) :
    grsCoset k z v y = (randomPoly F k).map fun f i => y i + v i * f.eval (z i) := by
  simp only [grsCoset, randomPoly, law_map, eval_finsetSum, eval_monomial]

theorem shamir_eq (t : ℕ) (z : Fin n → F) (s : F) :
    shamir t z s = (randomPoly F (t - 1)).map fun f i => s + z i * f.eval (z i) := by
  simp only [shamir, randomPoly, law_map, eval_finsetSum, eval_monomial, Finset.mul_sum, pow_succ', mul_left_comm]

/-- Fewer than `t` shares are uniform. -/
theorem shamir_restrict (hz : ValidPoints z) {Θ : Finset (Fin n)} (few : #Θ < t) (s : F) :
    (shamir t z s).map (fun x (i : Θ) => x i) = unif (Θ → F) := by
  rw [shamir_eq, randomPoly_eq, law_map, law_map, ← law_add_left fun _ : Θ => s]
  refine law_comp (law_of_surjective (AddMonoidHom.mk' (fun (f : degreeLT F (t - 1)) (i : Θ) => z i * f.val.eval (z i))
    fun f g => by ext; simp [mul_add]) fun y => ?_) ((fun _ => s) + ·)
  obtain ⟨f, hf, values⟩ := exists_mem_degreeLT_eval_eq (s := (univ : Finset Θ)) (v := fun i => z i)
    (hz.1.comp Subtype.val_injective).injOn fun i => y i / z i
  refine ⟨⟨f, degreeLT_mono (by simp; omega) hf⟩, _root_.funext fun i => ?_⟩
  show z i * f.eval (z i) = y i
  rw [values i (mem_univ i), mul_div_cancel₀ _ (hz.2 i)]

/-- Given the shares in `Θ`, the others can be redrawn from a coset of a code of dimension `k`. -/
theorem shamir_redraw (hz : ValidPoints z) {Θ : Finset (Fin n)} (room : k + #Θ < t) :
    ∃ v : Fin n → F, (∀ i, v i ≠ 0) ∧ ∀ s, shamir t z s =
      (shamir t z s).bind fun y => (grsCoset k z v y).map fun x i => if i ∈ Θ then y i else x i := by
  classical
  set Z := vanishing (Θ.image z)
  have root (i : Fin n) : Z.eval (z i) = 0 ↔ i ∈ Θ := by simp [Z, hz.1.eq_iff]
  have deg : Z.natDegree + k ≤ t - 1 := by rw [natDegree_vanishing, card_image_of_injective _ hz.1]; omega
  refine ⟨fun i => if i ∈ Θ then 1 else z i * Z.eval (z i), fun i => by by_cases h : i ∈ Θ <;> simp [h, root, hz.2 i],
    fun s => ?_⟩
  have shifted : randomPoly F (t - 1) = (randomPoly F k).bind fun g => (randomPoly F (t - 1)).map (· + Z * g) := by
    rw [Law.bind_congr_support _ fun g hg => randomPoly_map_add (mul_mem_degreeLT (mem_support_randomPoly.1 hg) deg),
      Law.bind_const]
  rw [shamir_eq]
  conv_lhs => rw [shifted]
  refine Law.ext' fun φ => ?_
  simp only [grsCoset_eq, Law.ex_map, Law.ex_bind]
  rw [Law.ex_comm]
  refine Law.ex_congr _ fun f => Law.ex_congr _ fun g => congrArg φ (_root_.funext fun i => ?_)
  split_ifs with h
  · simp [(root i).2 h]
  · rw [eval_add, eval_mul]
    ring

end ShamirLeakage.Resilience
