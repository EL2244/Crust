import DualDistance.Background.ParityChecks
import DualDistance.Consequences.Advantage
import DualDistance.Consequences.ExpansionFactor
import DualDistance.Consequences.NearbyRates
import DualDistance.Explicit.Girth
import Shared.Algebra.Codes.Dual
import Shared.Cryptography.Ensembles
import Shared.LinearAlgebra.Rank

/-!
# Checks on the definitions

The dual distance is that of coding theory, and a repeated equation destroys it. Weak hardness holds in the two cases
where the noisy word is exactly uniform: at noise rate one half, and when the equations are independent. So easiness
fails at every higher rate, and some sparse families are hard at every rate. Expansion fails for every factor
above `k - 1`.
-/

namespace DualDistance
open Complexity Cryptography Finset Matrix

namespace System
variable (S : System)

/-- Any `D` rows are independent if and only if the dual of the code `{A s}` has minimum distance above `D`. -/
theorem dualDistanceAtLeast_iff_dual (D : ℕ) :
    S.DualDistanceAtLeast D ↔ (LinearCode.ofGenerator S.Aᵀ).dual.DistanceAtLeast (D + 1) := by
  simp only [dualDistanceAtLeast_iff, LinearCode.distanceAtLeast_succ_iff, LinearCode.dual_ofGenerator,
    LinearCode.mem_ofParityCheck, mulVec_transpose, Nat.cast_le]

/-- A repeated equation is a parity check of two equations. -/
theorem not_dualDistanceAtLeast_two {e e' : Fin S.M} (ne : e ≠ e') (same : S.A.row e = S.A.row e') :
    ¬ S.DualDistanceAtLeast 2 := fun h =>
  ne ((h {e, e'} (by exact_mod_cast card_le_two)).injOn (by simp) (by simp) same)

theorem noisyWord_of_independent (h : S.DualDistanceAtLeast S.M) (η : ℝ) : S.noisyWord η = unif (Str S.M) := by
  have onto : Function.Surjective S.A.mulVec := rank_eq_card_height_iff_surjective.1 <| rank_eq_card_height_iff.2
    fun v check => dualDistanceAtLeast_iff.1 h v check (by simpa using hammingNorm_le_card_fintype (x := v))
  have shift (c : Str S.M) : (unif (Str S.N)).bind (fun s => .pure (S.A *ᵥ s + c)) = unif _ :=
    (congrArg (Law.map · (· + c)) (law_of_surjective S.A.mulVecLin.toAddMonoidHom onto)).trans (law_add_right c)
  simp only [noisyWord, Law.map]
  rw [Law.bind_comm]
  simp only [shift, Law.bind_const]

end System

variable {S : ℕ → System} {η : ℝ}

/-- If the noisy word is exactly uniform, then no circuit has any advantage. -/
theorem weaklyHard_of_uniform (h : ∀ n, (S n).noisyWord η = unif _) : WeaklyHard S η := by
  refine fun _ _ => ⟨0, one_pos, .of_forall fun n D _ => ?_⟩
  have same : ((S n).noisy η).sample = ((S n).noisy η).matrix.prod (unif _) :=
    congrArg (Law.map · fun y => ((S n).A, y)) (h n)
  rw [same, sub_self, abs_zero]

/-- At noise rate one half, every family is hard. -/
theorem weaklyHard_half (S : ℕ → System) : WeaklyHard S (1 / 2) := weaklyHard_of_uniform fun n => (S n).noisyWord_half

/-- So no infinite family is easy at a higher rate. -/
theorem not_easy_of_half_lt (grows : ∀ n, n ≤ (S n).M) (h : 1 / 2 < η) : ¬ Easy S η :=
  fun easy => easy.not_weaklyHard grows (by norm_num) h (weaklyHard_half S)

/-- Independent equations are hard at every noise rate. -/
theorem weaklyHard_of_independent (h : ∀ n, (S n).DualDistanceAtLeast (S n).M) : WeaklyHard S η :=
  weaklyHard_of_uniform fun n => (S n).noisyWord_of_independent (h n) η

/-- So they are not easy at any positive rate. -/
theorem not_easy_of_independent (grows : ∀ n, n ≤ (S n).M) (h : ∀ n, (S n).DualDistanceAtLeast (S n).M) (hη : 0 < η) :
    ¬ Easy S η :=
  fun easy => easy.not_weaklyHard grows le_rfl hη (weaklyHard_of_independent h)

/-- Independent equations do not show their noise rate either. -/
theorem nearbyRatesHard_of_independent (h : ∀ n, (S n).DualDistanceAtLeast (S n).M) : NearbyRatesHard S η :=
  .of_eq fun n => congrArg (Law.map · fun y => ((S n).A, y))
    (((S n).noisyWord_of_independent (h n) _).trans ((S n).noisyWord_of_independent (h n) _).symm)

/-- Blocks of four variables, with an equation for each three of them. -/
abbrev triples (n : ℕ) : System :=
  ⟨n * 4, n * 4, .of fun e x => if e.divNat = x.divNat ∧ e.modNat ≠ x.modNat then 1 else 0⟩

theorem sparse_triples : Sparse triples 3 ∧ ∀ n, (triples n).DualDistanceAtLeast (triples n).M := by
  have count {n : ℕ} (a : Fin n) (b : Fin 4) : #{x : Fin (n * 4) | a = x.divNat ∧ b ≠ x.modNat} = 3 := by
    rw [card_equiv (t := {a} ×ˢ {b}ᶜ) finProdFinEquiv.symm fun x => by simp [eq_comm, and_comm]]
    simp [card_compl]
  refine ⟨⟨fun n e => ?_, ⟨1, fun n => by simp⟩, ⟨3, fun n x => ?_⟩, fun n => Nat.le_mul_of_pos_right n four_pos,
    show Shared.PolyBounded fun n => n * 4 by fun_prop⟩,
    fun n => System.dualDistanceAtLeast_iff.2 fun v check _ => funext fun e => ?_⟩
  · simpa [System.vars] using count e.divNat e.modNat
  · exact le_of_eq ((congrArg card (filter_congr fun e _ => by simp [eq_comm])).trans (count x.divNat x.modNat))
  · obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective e
    have block : ∀ w : Fin 4 → F2, (∀ c, ∑ c', (if c' ≠ c then w c' else 0) = 0) → ∀ c, w c = 0 := by decide
    refine block (fun c => v (finProdFinEquiv (a, c))) (fun c => ?_) b
    have : ∑ e, v e * (triples n).A e (finProdFinEquiv (a, c)) = 0 := congrFun check _
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, sum_comm] at this
    have div (p : Fin n × Fin 4) : (finProdFinEquiv p).divNat = p.1 := congrArg Prod.fst (finProdFinEquiv.left_inv p)
    have mod (p : Fin n × Fin 4) : (finProdFinEquiv p).modNat = p.2 := congrArg Prod.snd (finProdFinEquiv.left_inv p)
    simpa [ite_and, div, mod] using this

/-- The hypotheses and the conclusion of a conjecture on dual distance can hold together, at every noise rate. -/
theorem exists_weaklyHard : ∃ S, Sparse S 3 ∧ LinearDualDistance S ∧ ∀ η, WeaklyHard S η ∧ NearbyRatesHard S η :=
  ⟨triples, sparse_triples.1, ⟨1, one_pos, fun n => by simpa using sparse_triples.2 n⟩, fun _ =>
    ⟨weaklyHard_of_independent sparse_triples.2, nearbyRatesHard_of_independent sparse_triples.2⟩⟩

/-- At noise rate one half, hardness is also exponential, in any quantity. -/
theorem exponentiallyHard_half (S : ℕ → System) (D : ℕ → ℝ) : ExponentiallyHard S (1 / 2) D := by
  refine ⟨1, one_pos, .of_forall fun n test _ => ?_⟩
  rw [(S n).sample_half, sub_self, abs_zero]
  positivity

/-- No sparse family expands by more than `k - 1`, even on sets of `N ^ Ω(1)` equations. -/
theorem not_polynomiallyExpanding {k : ℕ} {α : ℝ} (sparse : Sparse S k) (hk : 2 ≤ k) (hα : k - 1 < α) :
    ¬ PolynomiallyExpanding S α := fun ⟨_, hc, expands⟩ => hα.not_ge <| sparse.le_of_expanding hk
  ((tendsto_rpow_atTop hc).comp (tendsto_natCast_atTop_atTop.comp sparse.tendsto_N)) expands

theorem not_linearlyExpanding {k : ℕ} {α : ℝ} (sparse : Sparse S k) (hk : 2 ≤ k) (hα : k - 1 < α) :
    ¬ LinearlyExpanding S α := fun ⟨_, hδ, expands⟩ => hα.not_ge <| sparse.le_of_expanding hk
  ((tendsto_natCast_atTop_atTop.comp sparse.tendsto_N).const_mul_atTop hδ) expands

/-- The lemmas of Section 5 are about a system that exists for every field and every `m ≥ 1`. -/
theorem Explicit.nonempty_unrolled (F : Type) {r m : ℕ} [Field F] [Fintype F] [SquareField F r] (hm : 1 ≤ m) :
    Nonempty (Unrolled F r m) :=
  ⟨.ofEquiv (move_injective hm) (Finite.equivFin _).symm (Finite.equivFin _).symm⟩

end DualDistance
