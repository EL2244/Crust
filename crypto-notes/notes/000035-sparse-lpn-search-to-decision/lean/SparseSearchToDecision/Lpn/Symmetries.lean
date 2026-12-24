import SparseSearchToDecision.Estimator.PlugIn
import SparseSearchToDecision.Samples

/-!
# Two symmetries of sparse LPN

Without knowing the key, anyone can add a known vector to it, by adjusting the labels. Anyone can also exchange two of
its bits, by renaming the positions in the tuples. So samples for one key can be used to run a test on related keys.
-/

noncomputable section
namespace SparseSearchToDecision.Lpn
open Complexity Cryptography Finset Function

variable {ι K : Type} [Fintype ι] [Fintype K] {n k : ℕ}

/-- The paper's `x(a)`: the sum of the bits of `x` at the positions of `a`. -/
def parity (x : Str n) (a : Tuple n k) : F2 := ∑ e, x (a e)

theorem parity_add (x y : Str n) (a : Tuple n k) : parity (x + y) a = parity x a + parity y a := sum_add_distrib

/-- The shift `z + Δ` of a sample. -/
def shift (Δ : Str n) (z : Sample n k) : Sample n k := (z.1, z.2 + parity Δ z.1)

theorem shift_shift (Δ Δ' : Str n) (z : Sample n k) : shift Δ' (shift Δ z) = shift (Δ + Δ') z := by
  simp only [shift, parity_add, add_assoc]

/-- The sample with the names of the positions `u` and `v` exchanged. -/
def exchange (u v : Fin n) (z : Sample n k) : Sample n k := (fun e => Equiv.swap u v (z.1 e), z.2)

variable [NeZero n] (model : Positions) (η : ℝ)

theorem sample_noisyXor (x : Str n) : model.sample (noisyXor η) x =
    (model.tuple n k).bind fun a => (bernoulliBit η).map fun noise => (a, parity x a + noise) := rfl

/-- Shifting maps `μ_x` to `μ_(x + Δ)`. -/
theorem sample_map_shift (x Δ : Str n) :
    (model.sample (noisyXor η : Predicate k) x).map (shift Δ) = model.sample (noisyXor η) (x + Δ) := by
  simp only [sample_noisyXor, Law.bind_map, Law.map_map, shift, parity_add]
  exact Law.bind_congr _ fun a => Law.map_congr _ fun noise => by rw [add_right_comm]

/-- Exchanging two positions in the tuples exchanges these bits of the key. -/
theorem sample_map_exchange (P : Predicate k) (x : Str n) (u v : Fin n) :
    (model.sample P x).map (exchange u v) = model.sample P (x ∘ Equiv.swap u v) := by
  conv_rhs => rw [Positions.sample, ← model.tuple_map_perm (Equiv.swap u v)]
  simp [Positions.sample, exchange, comp_def]

theorem lists_map {Z : Type} (μ : Law Z) (f : Z → Z) :
    lists (μ.map f) ι K = (lists μ ι K).map fun W i j => f (W i j) := by
  simp only [lists, Law.iid, Law.pi_map]

/-- The paper's `acc(x)`: the probability that the test `T` accepts lists of samples for the key `x`. -/
def acceptance (T : (ι → K → Sample n k) → Law F2) (x : Str n) : ℝ :=
  ((lists (model.sample (noisyXor η) x) ι K).bind T).pr (· = 1)

variable (T : (ι → K → Sample n k) → Law F2) (x : Str n)

theorem acceptance_add (Δ : Str n) :
    acceptance model η T (x + Δ) = acceptance model η (fun W => T fun i j => shift Δ (W i j)) x := by
  rw [acceptance, ← sample_map_shift, lists_map]
  rfl

theorem acceptance_comp_swap (u v : Fin n) : acceptance model η T (x ∘ Equiv.swap u v) =
    acceptance model η (fun W => T fun i j => exchange u v (W i j)) x := by
  rw [acceptance, ← sample_map_exchange, lists_map]
  rfl

end SparseSearchToDecision.Lpn
