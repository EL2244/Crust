import Mathlib
import ThreeXors.Background.Probability.UniformOnSubspace
import Foundations.Prob.Hiding

/-! # Masked messages

Corollary 12.22(a). Many messages are masked by pseudorandom strings under independent keys, and a message may depend on
other keys. If it depends only on keys of smaller rank, so that there is no cycle, then the masked messages look jointly
uniform (`indist_unifOn_messages`). -/

open scoped Classical

noncomputable section

namespace Pke.Keys

variable {ι : Type} [Fintype ι] {K M : ι → Type} [∀ i, Finite (K i)] [∀ i, Nonempty (K i)] [∀ i, AddCommGroup (M i)]
  [∀ i, Module F2 (M i)] [∀ i, Finite (M i)] [∀ i, Bits (M i)] {W : ∀ i, Submodule F2 (M i)} {G : ∀ i, K i → M i}
  {s : ℕ} {ε : ℝ} (hG : ∀ i, law (G i) ≈[s, ε] unifOn (W i))
include hG

/-- Strings with independent keys that each look uniform on a subspace look jointly uniform on the product. -/
theorem indist_unifOn_pi :
    (law fun (k : ∀ i, K i) i => G i (k i)) ≈[s, Fintype.card ι * ε] unifOn (.pi Set.univ W) := by
  simpa only [unifOn_pi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    Indist.pi (Y := fun i => (Subtype.val : W i → M i)) hG

/-- Corollary 12.22(a): this remains true when each string masks a message `θ k i` that lies in its subspace and depends
only on keys of smaller rank. -/
theorem indist_unifOn_messages [∀ i, LinearBits (M i)] (rk : ι → ℕ) {θ : (∀ i, K i) → ∀ i, M i}
    (mem : ∀ k i, θ k i ∈ W i) (dep : ∀ i k k', (∀ j, rk j < rk i → k j = k' j) → θ k i = θ k' i) :
    (law fun (k : ∀ i, K i) i => G i (k i) + θ k i) ≈[s, Fintype.card ι * ε] unifOn (.pi Set.univ W) := by
  classical
  have main := Indist.triangular rk (P := fun (k : ∀ i, K i) i => G i (k i) + θ k i)
    (Y := fun i => (Subtype.val : W i → M i)) (e := fun _ => ε) (s := s)
    (fun i k k' own earlier => by rw [own, dep i k k' earlier]) fun i k => by
      have same (c) : θ (Function.update k i c) i = θ k i :=
        dep i _ _ fun j hj => Function.update_of_ne (by rintro rfl; exact hj.false) ..
      have shifted := (hG i).map_shift (f := (· + θ k i)) (by fun_prop)
      rw [unifOn_map_add (mem k i)] at shifted
      simp only [same, Function.update_self]
      exact shifted
  simpa only [unifOn_pi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using main

end Pke.Keys
