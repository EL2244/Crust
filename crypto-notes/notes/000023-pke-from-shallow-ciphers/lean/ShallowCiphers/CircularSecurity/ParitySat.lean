import ShallowCiphers.CircularSecurity.Verifiers
import ShallowCiphers.Definitions.OtherHypotheses

/-! # From ⊕SAT to sums (Lemma 9.21(c))

One shallow function evaluates every De Morgan formula from its representation, and ⊕SAT asks for its sum over all
assignments. -/

noncomputable section
namespace ShallowCiphers
open Complexity Cryptography Filter

namespace DeMorgan
variable {v : ℕ}

theorem length_add_four (v e : ℕ) : length v e + 4 = 2 ^ e * (v + 5) := by
  induction e with
  | zero => simp [length]
  | succ e ih =>
    rw [length, pow_succ]
    linarith

/-- A leaf is an affine function with given coefficients. -/
theorem exists_leaf_evaluator (v : ℕ) : ∃ M : Str (v + 1) × Str v → F2, HasDepth M (v.log2 + 3) ∧
    ∀ (var : Option (Fin v)) c x, M (Fin.cons c fun i => if var = some i then 1 else 0, x) = var.elim 0 x + c := by
  have linear : HasDepth (fun z : Str (v + 1) × Str v => ∑ i : Fin v, z.1 i.succ * z.2 i) (0 + 1 + (v.log2 + 1)) :=
    .sum (by simpa using Nat.lt_log2_self.le) fun i => .gate (· * ·) (.of_proj (by fun_prop)) (.of_proj (by fun_prop))
  refine ⟨_, (HasDepth.gate (g := fun z => z.1 0) (· + ·) linear (.of_proj (by fun_prop))).mono (by omega),
    fun var c x => ?_⟩
  cases var <;> simp

/-- The unit vector selects one of four gates. -/
theorem exists_gate_evaluator {l d : ℕ} {M : Str l × Str v → F2} (shallow : HasDepth M d) (op : Fin 4 → F2 → F2 → F2) :
    ∃ M' : Str (4 + (l + l)) × Str v → F2, HasDepth M' (d + 4) ∧ ∀ (θ : Fin 4) y y' x,
      M' (Fin.append (fun i => if θ = i then 1 else 0) (Fin.append y y'), x) = op θ (M (y, x)) (M (y', x)) := by
  have child (side : Fin l → Fin (l + l)) :
      HasDepth (fun z : Str (4 + (l + l)) × Str v => M (fun j => z.1 (Fin.natAdd 4 (side j)), z.2)) d :=
    shallow.comp_proj (by fun_prop)
  have unit (θ : Fin 4) : HasDepth (fun z : Str (4 + (l + l)) × Str v => z.1 (Fin.castAdd _ θ)) (d + 1) :=
    .of_proj (by fun_prop)
  refine ⟨_, HasDepth.sum (ι := Fin 4) (k := 2) (by simp) fun θ =>
    .gate (· * ·) (unit θ) (.gate (op θ) (child (Fin.castAdd l)) (child (Fin.natAdd l))), fun θ y y' x => ?_⟩
  simp only [Fin.append_left, Fin.append_right, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem exists_evaluator (v e : ℕ) : ∃ M : Str (length v e) × Str v → F2, HasDepth M (v.log2 + 3 + 4 * e) ∧
    ∀ (φ : DeMorgan v e) x, M (φ.code, x) = φ.val x := by
  induction e with
  | zero =>
    obtain ⟨M, shallow, evaluates⟩ := exists_leaf_evaluator v
    exact ⟨M, shallow, fun | leaf var c => evaluates var c⟩
  | succ e ih =>
    obtain ⟨M, shallow, children⟩ := ih
    obtain ⟨M', shallow', evaluates⟩ := exists_gate_evaluator shallow fun θ a b => if θ.val ≤ a.val + b.val then 1 else 0
    exact ⟨M', shallow', fun | gate θ left right, x => (evaluates θ _ _ x).trans (by rw [children, children, val])⟩

end DeMorgan

theorem ParitySatIsHard.sums {σ : ℝ} (hard : ParitySatIsHard σ) : SumsAreHard σ := by
  obtain ⟨d, hard⟩ := hard
  refine ⟨3 * (4 * d + 4), ?_⟩
  filter_upwards [hard, eventually_ge_atTop 3, tendsto_log2.eventually_ge_atTop 1] with v hard large log_pos
  obtain ⟨M, shallow, evaluates⟩ := DeMorgan.exists_evaluator v (d * v.log2)
  refine ⟨_, ?_, M, (shallow.mono (by linarith)).hasProgram_of_log (by omega),
    fun sums => hard ⟨_, sums, fun φ => by simp only [evaluates]⟩⟩
  calc _ ≤ 2 ^ (d * v.log2) * (v + 5) := by rw [← DeMorgan.length_add_four]; omega
    _ ≤ v ^ d * v ^ 2 := Nat.mul_le_mul (two_pow_mul_log2_le (by omega) d) (by nlinarith)
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)

end ShallowCiphers
