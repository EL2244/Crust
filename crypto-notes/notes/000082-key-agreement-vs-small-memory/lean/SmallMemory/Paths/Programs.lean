import SmallMemory.Paths.Operators
import SmallMemory.Paths.Touching
import Shared.Quantum.Definitions.Queries
import Shared.Probability.Part

/-!
# Programs and their intervals (Section 6.3)

A program is Eve with her channels purified, so that each step discards a register. Its queries go to a *partial* oracle, which
annihilates the inputs at which it is undefined. That is how the paths through some rows are left out.
-/

noncomputable section
namespace SmallMemory
open Matrix Finset Shared.Quantum
open scoped Kronecker
variable {X Y Work : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
  [Fintype Work] [DecidableEq Work]

/-- A query to a partial oracle: `|x, y⟩ ↦ |x, y + O x⟩` where `O x` is defined, and `0` elsewhere. -/
def query (O : X → Option Y) : Op ((X × Y) × Work) :=
  of fun r w => (O w.1.1).elim 0 fun y => ket ((w.1.1, w.1.2 + y), w.2) r

omit [Fintype X] [Fintype Y] [Fintype Work] in
theorem query_some (H : X → Y) : query (fun x => some (H x)) = standardOracle H ⊗ₖ (1 : Op Work) := by
  ext ⟨r, s⟩ ⟨w, t⟩
  by_cases h : s = t <;> simp [query, standardOracle, basisMap_apply, ket_apply, h]

theorem normSq_query_mulVec_le (O : X → Option Y) (ψ : Ket ((X × Y) × Work)) : normSq (query O *ᵥ ψ) ≤ normSq ψ := by
  let shift (w : (X × Y) × Work) := ((w.1.1, w.1.2 + (O w.1.1).getD 0), w.2)
  have injective : Function.Injective shift := by
    rintro ⟨⟨x, y⟩, w⟩ ⟨⟨x', y'⟩, w'⟩ h
    obtain rfl : x = x' := congrArg (·.1.1) h
    simpa [shift] using h
  have : query O = basisMap shift * proj fun w => (O w.1.1).isSome := by
    ext r w
    rcases h : O w.1.1 <;> simp [query, proj, basisMap_apply, ket_apply, shift, h]
  rw [this, ← mulVec_mulVec, (isIsometry_basisMap injective).normSq_mulVec]
  exact norm₂_le_norm₂.1 (norm₂_proj_mulVec_le _ ψ)

/-- **Definition 6.3.** The maps `C_i`, each of norm at most 1, that come before the queries. Each discards a register with the
basis `Junk`. The first one is initialized: it annihilates all basis states but `start`. -/
structure Program (X Y Work : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Work] [DecidableEq Work] where
  length : ℕ
  Junk : Type
  [fintype : Fintype Junk]
  [nonempty : Nonempty Junk]
  map : ℕ → Junk → Op ((X × Y) × Work)
  weight_map_le : ∀ i ψ, weight (map i) ψ ≤ normSq ψ
  start : (X × Y) × Work
  initialized : ∀ e w, w ≠ start → map 0 e *ᵥ ket w = 0

attribute [instance] Program.fintype Program.nonempty

namespace Program
variable (P : Program X Y Work)

/-- The ring in which the operators of all intervals of `P` lie. -/
abbrev Operator : Type := (Fin (P.length + 1) → P.Junk) → Op ((X × Y) × Work)

/-- The map `C_i` and then a query. After the end of the program there are only queries. -/
def step (O : X → Option Y) (i : ℕ) : P.Operator := fun e =>
  query O * if h : i < P.length + 1 then P.map i (e ⟨i, h⟩) else 1

/-- The operator of the interval of `q` queries that begins after `a` queries. -/
def run (O : X → Option Y) (a : ℕ) : ℕ → P.Operator
  | 0 => 1
  | q + 1 => P.step O (a + q) * run O a q

variable (O : X → Option Y)

theorem run_add (a q q' : ℕ) : P.run O a (q + q') = P.run O (a + q) q' * P.run O a q := by
  induction q' with
  | zero => simp [run]
  | succ q' ih => rw [← add_assoc, run, run, ih, mul_assoc, add_assoc]

theorem during_step (i : ℕ) : During i (i + 1) (P.step O i) := fun e e' h => by
  unfold step
  split_ifs with hi
  · rw [h ⟨i, hi⟩ ⟨le_rfl, Nat.lt_succ_self i⟩]
  · rfl

theorem during_run (a q : ℕ) : During a (a + q) (P.run O a q) := by
  induction q with
  | zero => exact fun _ _ _ => rfl
  | succ q ih => exact (P.during_step O (a + q)).mul ih (by omega) (by omega)

theorem gain_step_le (i : ℕ) : gain (P.step O i) ≤ 1 := by
  refine (gain_le_iff zero_le_one).2 fun ψ => ?_
  simp only [weight, step, ← mulVec_mulVec, one_pow, one_mul]
  refine (Law.ex_mono _ fun e => normSq_query_mulVec_le O _).trans ?_
  by_cases hi : i < P.length + 1
  · simp only [dite_eq_left hi]
    exact (ex_unif_comp (law_apply (K := fun _ => P.Junk) (⟨i, hi⟩ : Fin (P.length + 1)))
      fun e => normSq (P.map i e *ᵥ ψ)).trans_le (P.weight_map_le i ψ)
  · simp [hi]

theorem gain_step_mul_le {a i : ℕ} {A : P.Operator} (hA : During a i A) : gain (P.step O i * A) ≤ gain A :=
  ((P.during_step O i).gain_mul_le hA).trans (mul_le_of_le_one_left (apply_nonneg gain A) (P.gain_step_le O i))

theorem gain_run_le (a q : ℕ) : gain (P.run O a q) ≤ 1 := by
  induction q with
  | zero => exact (gain_le_iff zero_le_one).2 fun ψ => by simp [run, weight]
  | succ q ih => exact (P.gain_step_mul_le O (P.during_run O a q)).trans ih

theorem run_mulVec_ket_eq_zero {w : (X × Y) × Work} (hw : w ≠ P.start) (q : ℕ) (e) : P.run O 0 (q + 1) e *ᵥ ket w = 0 := by
  induction q with
  | zero => simp only [run, mul_one, step, add_zero, dite_eq_left (Nat.succ_pos _), ← mulVec_mulVec, P.initialized _ w hw, mulVec_zero]
  | succ q ih => rw [run, Pi.mul_apply, ← mulVec_mulVec, ih, mulVec_zero]

end Program
end SmallMemory
