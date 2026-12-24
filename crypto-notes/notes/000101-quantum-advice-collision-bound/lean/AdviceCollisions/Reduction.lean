import AdviceCollisions.Mean
import AdviceCollisions.Reduction.CollisionNumber
import AdviceCollisions.Reduction.Input
import AdviceCollisions.Reduction.LittleMemory
import AdviceCollisions.Reduction.Parameters
import AdviceCollisions.Reduction.ShortBlocks
import AdviceCollisions.Success

/-!
# From advice to an algorithm with little memory (Section 5)

We run the adversary on `S` salts, and let each run give the advice back to the next. Instead of the right advice we try every
basis state, which costs a factor `2 ^ S`, or two for each run. Together the runs form an algorithm without advice. It has little
memory, and its amplitude of success vanishes unless the input has `S` collisions. Proposition 5.2 bounds the mean of that
amplitude, and we take the `S`-th root.

- `Reduction/Runs` defines the runs and their input.
- `Blanks`, `Trace`, `ShortBlocks` and `Input` lead from the probability of success to the mean of an amplitude. `SmallRange` is
  the general lemma behind the short blocks.
- `CollisionNumber` and `LittleMemory` check the two hypotheses of the proposition. The folder `Memory` compresses a run.
- `Parameters` has the arithmetic.
-/

noncomputable section
namespace AdviceCollisions

namespace Adversary
variable {V Block : Type} [Fintype V] [DecidableEq V] [AddCommGroup V] [Fintype Block] [DecidableEq Block]
  {S₀ S T B h r L S' T' ℓ : ℕ}

/-- The amplitude with which `S` runs return a basis state to itself needs `S` collisions, and it is computed in little memory. So
its mean is small. -/
theorem ex_runs_le (A : Adversary V Block S₀ T) (hS₀ : S₀ ≤ S) (hT : 1 ≤ T) (p : Parameters (Fintype.card V) S T h r L S' T' ℓ)
    (shorten : Block → Fin r) (filler : V × Block → V) (tag : Fin r → Bool) (z : Fin S₀ → Bool) :
    (((blankWith V (1 / 2)).iid (Position V (Fin r) L S)).ex fun f => (A.runs shorten filler tag f z z).re) ≤
      (W S' T' h ℓ / (S ^ 2 * Fintype.card V)) ^ S := by
  have sizes : Sizes (Fintype.card (Position V (Fin r) L S)) (Fintype.card V) S' T' h ℓ S := by simpa using p.sizes
  have little_memory := A.isAmplitude_runs (k := S) hT p.one_le_L
    ((Nat.le_mul_of_pos_right _ (sizes.one_le_S.trans sizes.S_le_T)).trans sizes.log_le) shorten filler tag z
  have needs_collisions (f : Position V (Fin r) L S → Option V) (few : collisionNumber f < S) :
      A.runs shorten filler tag f z z = 0 := by rw [A.runs_eq_zero shorten filler tag few, Matrix.zero_apply]
  exact ex_re_le sizes
    (little_memory.mono p.queries (Nat.pow_le_pow_right two_pos ((Nat.add_le_add_right hS₀ _).trans p.space))) needs_collisions

/-- The reduction, for any suitable parameters. -/
theorem success_le (A : Adversary V Block S₀ T) (hS₀ : S₀ ≤ S) (hT : 1 ≤ T) (hB : B ≤ T)
    (p : Parameters (Fintype.card V) S T h r L S' T' ℓ) : A.success B ≤ 32 * (W S' T' h ℓ / (S ^ 2 * Fintype.card V)) := by
  have hS : 0 < S := p.sizes.one_le_k
  have : Nonempty (Fin r) := ⟨⟨0, lt_of_lt_of_le (by positivity) p.short⟩⟩
  obtain ⟨shorten, filler, tag, shortened⟩ := A.exists_shorten (Short := Fin r) (k := S) ((1 / 2) ^ L) (by simpa using p.short)
  have small := A.ex_runs_le hS₀ hT p shorten filler tag
  have nonneg : 0 ≤ W S' T' h ℓ / (S ^ 2 * Fintype.card V) := div_nonneg (by unfold W; positivity) (by positivity)
  generalize W S' T' h ℓ / (S ^ 2 * Fintype.card V) = w at small nonneg
  -- Step 3: blanks and tags.
  have shown : 1 / 4 * A.success B ≤ A.shownSuccess ((1 / 2) ^ L) :=
    A.success_le_shownSuccess hB (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
      (by rw [one_div_pow, mul_one_div, div_le_one (by positivity)]; exact_mod_cast p.spare)
  have power : A.shownSuccess ((1 / 2) ^ L) ^ S ≤ (2 * 2 * 2 * w) ^ S := calc
    -- Step 1: the trace replaces the advice.
    _ ≤ meanOverTables ((1 / 2) ^ L) (A.moment S) := A.shownSuccess_pow_le _ hS.ne'
    -- Step 2: short blocks.
    _ ≤ 2 * ((blankWith V ((1 / 2) ^ L)).iid (V × Fin r)).ex fun table =>
          A.moment S (table ∘ Prod.map id shorten) filler (tag ∘ shorten) := shortened
    -- Step 4: one input holds the table and the salts.
    _ = 2 * (2 ^ S * ∑ z, ((blankWith V (1 / 2)).iid (Position V (Fin r) L S)).ex fun f =>
          (A.runs shorten filler tag f z z).re) := by rw [A.ex_moment_eq]
    -- Proposition 5.2, for each diagonal entry. The paper treats them all at once, with a maximally entangled state.
    _ ≤ 2 * (2 ^ S * ∑ _z : Fin S₀ → Bool, w ^ S) := by gcongr with z; exact small z
    _ = 2 ^ 1 * 2 ^ S * 2 ^ S₀ * w ^ S := by simp [mul_assoc]
    _ ≤ 2 ^ S * 2 ^ S * 2 ^ S * w ^ S := by gcongr <;> first | exact one_le_two | exact hS
    _ = _ := by simp only [mul_pow]
  linarith [le_of_pow_le_pow_left₀ hS.ne' (by positivity) power]

/-- **Theorem 4.2,** for an adversary with at most `S` qubits of advice. -/
theorem success_le_bound (A : Adversary V Block S₀ T) (hN : 16 ≤ Fintype.card V) (hS₀ : S₀ ≤ S) (hS : 1 ≤ S)
    (hT : 1 ≤ T) (hB : B ≤ T) (hh : 1 ≤ h) : A.success B ≤ bound (Fintype.card V) S T h := by
  rcases le_or_gt 1 (bound (Fintype.card V) S T h) with trivial | nontrivial
  · exact (A.success_le_one B).trans trivial
  obtain ⟨r, L, S', T', ℓ, p, le_bound⟩ := exists_parameters hN hS hT hh nontrivial
  exact (A.success_le hS₀ hT hB p).trans le_bound

end Adversary

theorem explicit_bound : ExplicitBound := by
  intro V Block _ _ _ _ _ S T B h hN hS hT hB hh A
  exact A.success_le_bound hN le_rfl hS hT hB hh

end AdviceCollisions
