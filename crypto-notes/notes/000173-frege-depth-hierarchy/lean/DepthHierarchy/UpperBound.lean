import DepthHierarchy.UpperBound.Ordering
import DepthHierarchy.UpperBound.HiddenValues
import DepthHierarchy.UpperBound.Substitution
import DepthHierarchy.UpperBound.Expansion
/-!
# Reading the hidden values: the upper bound (Section 13)

Resolution refutes the ordering principle. Each lift adds one level to the refutation, of fan-in `q + 1`, and multiplies its cost by a
polynomial in the number of rows. We work with outlines of refutations throughout, and expand to LK once, at the end.

The exponents are not optimized. With `R ≤ n^36` rows, the ordering principle costs `R^16` and each lift a factor `R^62`, which makes
at most `n^(2808 (d+1))`. Expanding the outline cubes this.
-/
namespace DepthHierarchy
open ProofSystems LK

namespace Upper
open Lift
variable {τ : ThreeCNF} {q M R d n : ℕ}

/-- `LK_{d,k}` on the clauses of `τ`, with formulas of size at most `s`. -/
def bounded (τ : ThreeCNF) (d k : ℕ) {s : ℕ} (hs : 0 < s) (b : ℕ) : System τ.Var where
  clauses := Set.range τ.lit
  Allowed φ := DepthFanIn d k φ ∧ φ.size ≤ s
  allowed_lit l := ⟨.lit l, (Formula.size_lit l).trans_le hs⟩
  allowed_neg h := ⟨h.1.neg, (Formula.size_neg _).trans_le h.2⟩
  breadth := b + 2
  two_le := by omega

theorem System.budget_le {V : Type} (S : System V) {e c : ℕ} (hR : S.breadth + 1 ≤ R) (hc : 2 * e = c) : S.budget e ≤ R ^ c := by
  rw [budget, ← pow_mul, hc]; exact Nat.pow_le_pow_left hR c

/-- **Lemma 13.2.** A refutation of `τ` becomes one of its lift, with a new bottom level of fan-in `q + 1`. -/
theorem HasOutline.lift (hq : 0 < q) (hM : 0 < M) (hR : rows q M + 3 ≤ R) (h : HasOutline τ (Depth d) n) :
    HasOutline (lift q M τ) (DepthFanIn d (q + 1)) (n * R ^ 62) := by
  obtain ⟨S, clauses, allowed, proof⟩ := h
  have many : 2 * q < rows q M := by unfold rows; nlinarith
  have room : rows q M * (q + 2) ≤ R ^ 62 :=
    calc _ ≤ R ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have pos : 0 < R ^ 62 := Nat.pow_pos (by omega)
  let S' := bounded (DepthHierarchy.lift q M τ) d (q + 1) (Nat.mul_pos proof.pos pos) (rows q M)
  have wide : WideTerms S' := by
    refine ⟨fun c => ⟨c, rfl⟩, fun t ht => ⟨.bottomAnd ht, ?_⟩, hq, many, Nat.lt_add_of_pos_right (by omega)⟩
    calc (term t).size ≤ q + 2 := by rw [size_term]; omega
      _ ≤ rows q M * (q + 2) := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ _ := room.trans (Nat.le_mul_of_pos_left _ proof.pos)
  have small : ∀ ℓ : Literal τ.Var, ((hidden q (rows q M) ℓ).map Formula.size).sum ≤ R ^ 62 := fun ℓ =>
    (Complexity.sum_map_le_length_mul (n := q + 2) (List.forall_mem_map.2 fun r _ => by simp [size_term])).trans
      (by rwa [List.length_map, List.length_finRange])
  have reads : Reads S S' (hidden q (rows q M)) 27 :=
    { length := fun ℓ => (wide.fits (by simp)).length
      allowed := fun φ hφ b ψ hψ =>
        ⟨depth_subst (fun ℓ => List.forall_mem_map.2 fun r _ => .bottomAnd (by simp)) (allowed φ hφ).1 b ψ hψ,
          (List.le_sum_of_mem (List.mem_map_of_mem hψ)).trans ((size_subst pos small b φ).trans
            (Nat.mul_comm n _ ▸ Nat.mul_le_mul_left _ (allowed φ hφ).2))⟩
      has_value := fun y goal => wide.has_value (e := 12) y goal
      satisfies := fun C hC goal => by obtain ⟨c, rfl⟩ := clauses ▸ hC; exact wide.satisfies (e := 0) c goal
      one_value := fun ℓ _ ht _ ht' => wide.one_value (e := 9) ℓ ht ht' }
  exact ⟨S', rfl, fun _ => id, (reads.translate proof (by simp)).mono
    (Nat.mul_le_mul_left _ (S'.budget_le hR (by omega)))⟩

/-- One level for each lift. -/
theorem HasOutline.liftTimes (hq : 0 < q) (hM : 0 < M) (hR : rows q M + 3 ≤ R) (h : HasOutline τ (Depth 0) n) (d : ℕ) :
    HasOutline (liftTimes q M τ d) (Depth d) (n * (R ^ 62) ^ d) := by
  induction d with
  | zero => exact h.mono (fun _ => id) (by simp)
  | succ d ih => exact (ih.lift hq hM hR).mono (fun _ => DepthFanIn.depth) (by rw [pow_succ _ d, Nat.mul_assoc])

/-- The tables of `τ_{d,k,n}` have `n^O(1)` rows. -/
theorem rows_le {D : ℕ} (hn : 2 ≤ n) (hq : q ≤ n ^ 9) (hD : D ≤ n ^ 9) : rows q (2 ^ 14 * D) + 3 ≤ n ^ 36 := by
  have := Nat.mul_le_mul hD hq
  have : 0 < n ^ 9 * n ^ 9 := by positivity
  calc rows q (2 ^ 14 * D) + 3 = 163840 * (D * q) + 4 := by unfold rows; ring
    _ ≤ 2 ^ 18 * (n ^ 9 * n ^ 9) := by omega
    _ ≤ n ^ 18 * (n ^ 9 * n ^ 9) := by gcongr
    _ = n ^ 36 := by ring

theorem separating_outline {k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    HasOutline (separating d k n) (DepthFanIn d (k + 1)) (n ^ (2808 * (d + 1))) := by
  have pos : 0 < k * (8 * n) * (8 * n) := by positivity
  have hm : k * (8 * n) * (8 * n) ≤ n ^ 9 :=
    calc k * (8 * n) * (8 * n) = k * (2 ^ 3 * n) * (2 ^ 3 * n) := rfl
      _ ≤ n * (n ^ 3 * n) * (n ^ 3 * n) := by gcongr
      _ = n ^ 9 := by ring
  have hD : k * (8 * n) ≤ n ^ 9 := (Nat.le_mul_of_pos_right _ (by omega)).trans hm
  have hk' : k ≤ n ^ 9 := (Nat.le_mul_of_pos_right _ (by omega)).trans hD
  have points : k * (8 * n) * (8 * n) + 3 ≤ n ^ 36 := le_trans (by unfold rows; omega) (rows_le hn hm (hk.trans hk'))
  have base := (ordering_outline pos).mono (fun _ => id) (Nat.pow_le_pow_left points 16)
  have inner := HasOutline.liftTimes pos (by positivity) (rows_le hn hm hD) base d
  have outer := HasOutline.lift hk (by positivity) (rows_le hn hk' hk') inner
  refine HasOutline.mono outer (fun _ => id) ?_
  simp only [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)

end Upper

/-- **Proposition 13.3**, for any numbering of the variables. -/
theorem upper_bound : ∃ c : ℕ, ∀ d k n : ℕ, 2 ≤ n → 1 ≤ k → k ≤ n → ∀ name (Φ : CNF ℕ), (separating d k n).Renamed name Φ →
    ∃ lines, LK.Refutation (DepthFanIn d (k + 1)) Φ lines ∧ LK.size lines ≤ n ^ (c * (d + 1)) := by
  refine ⟨8428, fun d k n hn hk hkn name Φ renamed => ?_⟩
  obtain ⟨named, refutation, small⟩ := (Upper.separating_outline (d := d) hn hk hkn).refutation
  obtain ⟨lines, refutation, same⟩ := Upper.refutation_rename renamed refutation
  refine ⟨lines, refutation, ?_⟩
  calc LK.size lines ≤ 2 ^ 4 * (n ^ (2808 * (d + 1))) ^ 3 := same.trans_le small
    _ ≤ n ^ 4 * (n ^ (2808 * (d + 1))) ^ 3 := by gcongr
    _ ≤ n ^ (8428 * (d + 1)) := by rw [← pow_mul, ← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)

end DepthHierarchy
