import LossyFunctions.OneShot.Partners
import LossyFunctions.OneShot.Simulation
import LossyFunctions.OneShot.Span
import LossyFunctions.Setting.Efficient
import Shared.Complexity.PolyTime

/-!
# Bloating the dual

The third program is made to accept one more syndrome, a secret and uniform `α`. The attacker does not notice. Nor can
it keep the differences that it finds orthogonal to `α`, because their span would then give `α` away. Shmueli and
Zhandry enlarge each coset's dual independently, and need a lossy function to make the cosets few. Here one `α` serves
for all of them.
-/

noncomputable section
namespace LossyFunctions.OneShot
open Complexity Cryptography Filter Function Matrix Regime

variable [Regime] [Attackers] {n c : Scale} {P : PermutableFamily}

/-- The conclusion of Proposition 9.1, for inputs of `n` bits and keys of `c` bits. -/
def ModesAlike (P : PermutableFamily) (n c : Scale) : Prop :=
  ∀ F : ∀ i, (Str (n i + 1) → Str (clawLength (n i))) → ℝ, Observer c F →
    Alike (fun i => (unif _).ex fun K => F i (clawProgram P true (n i) (c i) K))
      fun i => (unif _).ex fun K => F i (clawProgram P false (n i) (c i) K)

/-- A test that accepts exactly one random point looks like one that accepts nothing. The test asks whether its input is
the partner of a random input of the other half. -/
theorem ModesAlike.point (h : ModesAlike P n c) (le : n ≤ c) {F : ∀ i, (Str (n i) → Prop) → ℝ} (hF : Observer c F) :
    Alike (fun i => F i fun _ => False) fun i => (unif (Str (n i))).ex fun α => F i (· = α) := by
  have := h (fun i f => (unif (Str (n i))).ex fun a => F i fun w => f (Fin.cons 0 w) = f (Fin.cons 1 a))
    fun {K} _ _ f hf => .average (φ := fun i k a => F i fun w => f i k (Fin.cons 0 w) = f i k (Fin.cons 1 a))
      (hF (fun i (p : K i × Str (n i)) w => f i p.1 (Fin.cons 0 w) = f i p.1 (Fin.cons 1 p.2)) (by small))
  have same (i) (π π' : Equiv.Perm (Str (n i))) :
      ((unif (Str (n i))).ex fun a => F i fun w => π w = π' a) = (unif (Str (n i))).ex fun α => F i (· = α) := by
    rw [← ex_unif_equiv (π'.trans π.symm) fun α => F i (· = α)]
    simp [Equiv.eq_symm_apply]
  simpa [clawProgram_eq_iff, pairOfPermutations, same] using this

omit [Attackers] in
/-- Gaussian elimination. -/
theorem small_notMem_span {R : Index → ℕ} (hR : Poly ⊤ R) (Δ : ∀ i, Str (n i)) :
    Small ⊤ fun i (v : Fin (R i) → Str (n i)) => Δ i ∉ Submodule.span F2 (Set.range v) := by
  have solve := Small.of_efficient (s := ⊤) (X := fun a : ℕ × ℕ => (Fin a.1 → Str a.2) × Str a.2) (Y := fun _ => F2)
    (f := fun _ p => if ∃ x, (Matrix.of fun l j => p.1 j l) *ᵥ x = p.2 then 1 else 0) (by unfold Efficient; polytime)
    (by ptime) (by ptime) (fun i => (R i, n i)) (by small)
  have test := (solve.comp (X := fun i => Fin (R i) → Str (n i)) (f := fun i v => (v, Δ i)) (by small)).eq
    (f' := fun _ _ => 0) (by small)
  refine test.congr fun i v => ?_
  have (x : Fin (R i) → F2) : (Matrix.of fun l j => v j l) *ᵥ x = ∑ j, x j • v j :=
    funext fun l => by simp [mulVec, dotProduct, mul_comm]
  simp [Submodule.mem_span_range_iff_exists_fun, this]

/-- **Bloating the dual.** Suppose that, whenever the test accepts just `α`, the outcome is nearly always orthogonal to
`α`. Then it is nearly always zero when the test accepts nothing. -/
theorem ModesAlike.bloat (h : ModesAlike P n c) (le : n ≤ c) {μ : ∀ i, (Str (n i) → Prop) → Law (Str (n i))}
    (hμ : Experiment c μ)
    (orthogonal : ∀ α : ∀ i, Str (n i), Alike (fun i => (μ i (· = α i)).pr (· ⬝ᵥ α i ≠ 0)) fun _ => 0) :
    Alike (fun i => (μ i fun _ => False).pr (· ≠ 0)) fun _ => 0 := by
  refine .of_bound fun f hf => ?_
  have hR : Poly ⊤ fun i => 6 * f i * n i := by small
  have same := uniformly (P := fun _ _ => True) (Q := fun i Δ => (6 * f i : ℕ) *
      |missed (μ i fun _ => False) (6 * f i * n i) Δ -
        (unif (Str (n i))).ex fun α => missed (μ i (· = α)) (6 * f i * n i) Δ| ≤ 1) fun Δ _ =>
    (h.point le (F := fun i test => missed (μ i test) (6 * f i * n i) (Δ i))
      fun g hg => ((hμ g hg).iid hR).pr (small_notMem_span hR Δ)).bound (fun i => 6 * f i) (by small)
  have rare := uniformly (P := fun _ _ => True)
    (Q := fun i α => (6 * f i * (6 * f i * n i) : ℕ) * |(μ i (· = α)).pr (· ⬝ᵥ α ≠ 0) - 0| ≤ 1)
    fun α _ => (orthogonal α).bound (fun i => 6 * f i * (6 * f i * n i)) (by small)
  filter_upwards [same, rare] with i same rare
  simp only [sub_zero, abs_of_nonneg (Law.pr_nonneg _ _)] at rare ⊢
  have := mul_pr_ne_zero_le (μ i fun _ => False) (fun α => μ i (· = α)) (6 * f i) (fun α => rare α trivial)
    fun Δ => same Δ trivial
  rw [Nat.cast_mul, Nat.cast_ofNat] at this
  linarith

end LossyFunctions.OneShot
