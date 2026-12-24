import LovaszSchrijver.Proofs.Lines
import Shared.Probability.Duality.Farkas

/-!
# Split cuts are derivable in three lines (Section 3.2)
-/

noncomputable section

namespace LSLowerBound.BranchAndCut
open ProofSystems Finset
variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] {Φ : CNF V}

/-- The line `a x ≤ b`, for a linear form `a`. -/
def atMost (a : (V → ℝ) →ₗ[ℝ] ℝ) (b : ℝ) : Line V := .everywhere fun x => b - a (cubePoint x)

theorem atMost_linear (a : (V → ℝ) →ₗ[ℝ] ℝ) (b : ℝ) : (atMost a b).Linear := by
  obtain ⟨p, degree, eq⟩ := a.hasDegreeLE
  exact Line.everywhere_linear ((HasDegreeLEIn.const b).sub ⟨p, degree, fun x => eq _⟩)

variable {a : ι → (V → ℝ) →ₗ[ℝ] ℝ} {b : ι → ℝ} {c : (V → ℝ) →ₗ[ℝ] ℝ} {d : ℝ}

/-- If `c x ≤ d` holds on one side `s x ≤ r` of the split, then the Sum rule derives it up to a multiple of `r - s x`. -/
theorem exists_side (bounds : ∀ v, (∃ i, a i = .proj v ∧ b i = 1) ∧ ∃ i, a i = -.proj v ∧ b i = 0)
    {s : (V → ℝ) →ₗ[ℝ] ℝ} {r : ℝ} (valid : ∀ x, (∀ i, a i x ≤ b i) → s x ≤ r → c x ≤ d) {old : List (Line V)}
    (known : ∀ i, atMost (a i) (b i) ∈ old) (one : atMost 0 1 ∈ old) :
    ∃ α ≥ (0 : ℝ), ∃ ps ⊆ old, Infers Φ ps (atMost (c - α • s) (d - α * r)) := by
  obtain ⟨y, hy, forms, total⟩ := farkas_homogenized (fun o : Option ι => o.elim s a) (fun o => o.elim r b) c d
    fun x t ht hx => by
      rcases ht.eq_or_lt with rfl | ht
      · obtain rfl : x = 0 := funext fun v => by
          obtain ⟨⟨i, hi, -⟩, j, hj, -⟩ := bounds v
          exact le_antisymm (by simpa [hi] using hx (some i)) (by simpa [hj] using hx (some j))
        simp
      · have scaled (f : (V → ℝ) →ₗ[ℝ] ℝ) (e : ℝ) : f (t⁻¹ • x) ≤ e ↔ f x ≤ e * t := by
          rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ ht, mul_comm]
        exact (scaled c d).1 (valid _ (fun i => (scaled _ _).2 (hx (some i))) ((scaled _ _).2 (hx none)))
  simp only [Fintype.sum_option, Option.elim] at forms total
  refine ⟨y none, hy none, _, ?_, .sum ((d - (y none * r + ∑ i, y (some i) * b i), atMost 0 1) ::
    univ.toList.map fun i => (y (some i), atMost (a i) (b i))) (List.forall_mem_cons.2 ⟨⟨sub_nonneg.2 total,
      Line.everywhere_serves _ _⟩, List.forall_mem_map.2 fun i _ => ⟨hy _, Line.everywhere_serves _ _⟩⟩) fun x _ => ?_⟩
  · exact List.cons_subset.2 ⟨one, List.forall_mem_map.2 (List.forall_mem_map.2 fun i _ => known i)⟩
  · simp [atMost, Line.everywhere, Function.comp_def, mul_sub, ← forms]
    ring

/-- **Split cuts.** Suppose that `c x ≤ d` holds at every real point of the polytope of the lines `a i x ≤ b i` at which an
integer form is at most `t` or at least `t + 1`. If the lines include `0 ≤ 1` and the bounds on the variables, then
`c x ≤ d` follows in three more lines. -/
theorem split_cut (bounds : ∀ v, (∃ i, a i = .proj v ∧ b i = 1) ∧ ∃ i, a i = -.proj v ∧ b i = 0) (q : V → ℤ) (t : ℤ)
    (valid : ∀ x, (∀ i, a i x ≤ b i) → ∑ v, q v * x v ≤ t ∨ t + 1 ≤ ∑ v, q v * x v → c x ≤ d) {old : List (Line V)}
    (derivation : Derivation (Infers Φ) old) (known : ∀ i, atMost (a i) (b i) ∈ old) (one : atMost 0 1 ∈ old) :
    ∃ l l', Derivation (Infers Φ) (atMost c d :: l :: l' :: old) := by
  let s : (V → ℝ) →ₗ[ℝ] ℝ := ∑ v, (q v : ℝ) • .proj v
  have hs (x) : s x = ∑ v, q v * x v := by simp [s]
  obtain ⟨α, hα, ps, sub, low⟩ := exists_side (Φ := Φ) bounds (s := s) (r := t)
    (fun x h le => valid x h (.inl (hs x ▸ le))) known one
  obtain ⟨β, hβ, qs, sub', high⟩ := exists_side (Φ := Φ) bounds (s := -s) (r := -(t + 1))
    (fun x h le => valid x h (.inr (hs x ▸ neg_le_neg_iff.1 le))) known one
  refine ⟨_, _, ((derivation.cons high sub').cons low (List.subset_cons_of_subset _ sub)).cons
    (.cut (atMost_linear c d) (atMost_linear (c - α • s) (d - α * t)) (atMost_linear (c - β • -s) (d - β * -(t + 1)))
      (Line.everywhere_serves _ _) (Line.everywhere_serves _ _) fun x _ low high => ?_)
    (List.cons_subset_cons _ (List.cons_subset_cons _ (List.nil_subset _)))⟩
  obtain ⟨z, hz⟩ : ∃ z : ℤ, s (cubePoint x) = z := ⟨∑ v, q v * cubePoint x v, by
    rw [hs]; push_cast; exact sum_congr rfl fun v _ => by cases h : x v <;> simp [cubePoint, h]⟩
  simp only [atMost, Line.everywhere, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.neg_apply, hz, smul_eq_mul]
    at low high ⊢
  rcases le_or_gt z t with le | lt
  · nlinarith [Int.cast_le (R := ℝ).2 le]
  · have : (t + 1 : ℝ) ≤ z := by exact_mod_cast lt
    nlinarith

end LSLowerBound.BranchAndCut
