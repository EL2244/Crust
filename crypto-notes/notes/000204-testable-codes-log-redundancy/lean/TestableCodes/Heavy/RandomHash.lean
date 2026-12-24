import TestableCodes.Heavy.FirstViolation
import TestableCodes.Heavy.Stable

/-!
# In a heavy window, a random hash has many odd buckets (Lemma 5.1)

This is a statement about testing Reed–Muller codes. The labels play no part in it.

If some short hash has more than `D` odd buckets, then a long random hash is likely to contain such a short one
(`Blocks.lean`). Otherwise `D` errors explain the checks of low degree (`Stable.lean`). We take these errors away, and
what remains violates a first check of high degree, which makes very many buckets odd (`FirstViolation.lean`).
-/

namespace TestableCodes
open Finset

variable {n K D : ℕ} {R : Submodule F₂ (Fin n → F₂)} {w : Word n}

/-- The least degree `K` of the checks that Section 4.2 allows for lists of size `D`. -/
def leastDegree (D : ℕ) : ℕ := (D + 1) * (D + 2) * 2 ^ ((D + 1) ^ 2 * (D + 2))

theorem four_mul_le_leastDegree (D : ℕ) : 4 * D ≤ leastDegree D :=
  le_trans (by linarith [Nat.le_mul_self D]) (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))

/-- If all the buckets of `w - x` are odd, then each of them is odd for `w` or contains an error of `x`. -/
theorem two_pow_le_numOdd_add {l : ℕ} {ψ : Fin l → R} {x : Word n} (odd : ∀ y, push (hash ψ) (w - x) y ≠ 0) :
    2 ^ l ≤ numOdd ψ w + hammingNorm x := calc
  2 ^ l = hammingNorm (push (hash ψ) (w - x)) := by simp [hammingNorm, odd]
  _ ≤ numOdd ψ w + numOdd ψ x := by rw [push_sub]; exact hammingNorm_sub_le _ _
  _ ≤ numOdd ψ w + hammingNorm x := Nat.add_le_add_left (hammingNorm_push_le _ x) _

/-- **Case 2.** Suppose that `D` errors explain the checks of degree `D + 2`, but not those of degree `K`. Take these
errors away. What remains makes `2 ^ l` buckets odd for some `l > D + 2`, and `D` errors cannot repair that. -/
theorem pr_many_odd_of_weight_le (light : weight (reedMuller R (D + 2)) w ≤ D) (heavy : D < weight (reedMuller R K) w) :
    1 / 4 ≤ (unif (Fin K → R)).pr (D < numOdd · w) := by
  obtain ⟨x, few, explains⟩ := weight_le_iff.1 light
  have violated : w - x ∉ (reedMuller R K).dual := fun h => heavy.not_ge (weight_le_iff.2 ⟨x, few, explains_iff.2 h⟩)
  obtain ⟨l, le, violates, passes⟩ := exists_first_violated violated
  have late : D + 2 < l := by
    by_contra! early
    exact violates (explains_iff.1 (explains.mono (reedMuller_mono le_rfl early)))
  have buckets : 2 * D < 2 ^ l := calc
    2 * D < 2 ^ (D + 1) := by have := D.lt_two_pow_self; omega
    _ ≤ 2 ^ l := Nat.pow_le_pow_right Nat.two_pos (by omega)
  -- Look at the first `l` forms of the hash.
  refine (passes.pr_all_odd violates).trans ?_
  rw [← pr_unif_comp (law_restrict (Fin.castLE_injective le))]
  refine Law.pr_mono _ fun ψ odd => ?_
  have many := two_pow_le_numOdd_add (ψ := ψ ∘ Fin.castLE le) odd
  have longer := numOdd_comp_le (w := w) ψ (Fin.castLE le)
  omega

/-- **Lemma 5.1.** If no `D` errors explain a word, then a random hash has more than `D` odd buckets with probability at
least `1 / 4`. -/
theorem pr_many_odd (large : leastDegree D ≤ K) (heavy : D < weight (reedMuller R K) w) :
    1 / 4 ≤ (unif (Fin K → R)).pr (D < numOdd · w) := by
  by_cases short : ∃ ψ : Fin ((D + 1) * (D + 2)) → R, D < numOdd ψ w
  · obtain ⟨ψ, many⟩ := short
    rw [leastDegree, mul_comm, sq, mul_assoc] at large
    exact le_trans (by norm_num) (pr_many_odd_of_short many large)
  · obtain ⟨m, ψ, few, stable⟩ := exists_stable_hash fun ψ => not_lt.1 (not_exists.1 short ψ)
    exact pr_many_odd_of_weight_le ((weight_le_of_stable stable).trans few) heavy

end TestableCodes
