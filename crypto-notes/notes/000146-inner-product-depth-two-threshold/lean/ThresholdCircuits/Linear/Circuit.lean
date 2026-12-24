import Shared.LinearAlgebra.OperatorNormBounds

/-!
# The value of a circuit is bounded by the norms of its gates

The bits `Seg` run from gate to gate, and the gates can be ordered so that each bit is written before it is read. We
absorb the gates one by one, last first, into the function at the outputs. A grid of crossings is such a circuit.
-/

noncomputable section

namespace ThresholdCircuits

open Finset Function Matrix

variable {Seg β C : Type}

/-- Two assignments with the same bits written at `e` agree where they agreed before. -/
theorem extend_congr {e : β → Seg} (inj : e.Injective) (y : β → Bool) {u u' : Seg → Bool} {s : Seg} (h : u s = u' s) :
    extend e y u s = extend e y u' s := by
  obtain ⟨i, rfl⟩ | no := em (∃ i, e i = s)
  · rw [inj.extend_apply, inj.extend_apply]
  · rw [extend_apply' _ _ _ no, extend_apply' _ _ _ no, h]

variable [Fintype Seg] [DecidableEq Seg] [Fintype β] [DecidableEq β]

/-- Overwriting some bits at random leaves a uniform assignment uniform. -/
theorem sum_resample {e : β → Seg} (inj : e.Injective) (G : (Seg → Bool) → ℝ) :
    ∑ u, ∑ y, G (extend e y u) = 2 ^ Fintype.card β * ∑ u, G u := by
  have exchange : Involutive fun p : (Seg → Bool) × (β → Bool) => (extend e p.2 p.1, fun i => p.1 (e i)) := by
    refine fun p => Prod.ext (funext fun s => ?_) (funext fun _ => inj.extend_apply ..)
    obtain ⟨i, rfl⟩ | h := em (∃ i, e i = s)
    exacts [inj.extend_apply .., (extend_apply' _ _ _ h).trans (extend_apply' _ _ _ h)]
  rw [← Fintype.sum_prod_type']
  exact (exchange.bijective.sum_comp fun p => G p.1).trans (by simp [Fintype.sum_prod_type_right])

/-- Absorbing a gate into a function `H` that ignores the inputs of the gate multiplies its norm by at most `‖M‖`. -/
theorem sum_gate_le {input output : β → Seg} (inj : input.Injective) (inj' : output.Injective)
    (M : Matrix (β → Bool) (β → Bool) ℝ) {H : (Seg → Bool) → ℝ} (reads : DependsOn H (Set.range input)ᶜ) :
    ∑ u : Seg → Bool, (∑ y, M y (fun i => u (input i)) * H (extend output y u)) ^ 2 ≤ M.opNorm ^ 2 * ∑ u, H u ^ 2 := by
  refine le_of_mul_le_mul_left (a := 2 ^ Fintype.card β) ?_ (by positivity)
  rw [← sum_resample inj, mul_left_comm, ← sum_resample inj', mul_sum]
  refine sum_le_sum fun u _ => ?_
  have ignores (x y : β → Bool) : H (extend output y (extend input x u)) = H (extend output y u) :=
    reads fun s hs => extend_congr inj' y (extend_apply' _ _ _ hs)
  simp only [ignores, inj.extend_apply]
  simpa only [l2Norm_sq_real, opNorm_transpose, mulVec, dotProduct, transpose_apply] using
    (opNorm_le_iff_sq Mᵀ.opNorm_nonneg).1 le_rfl fun y => H (extend output y u)

/-- The gate `c` reads the bits `input c` and writes the bits `output c`. No bit is read twice or written twice, and a
bit is written at an earlier time than it is read. -/
structure IsAcyclic (input output : C → β → Seg) (time : C → ℕ) : Prop where
  read_once : ∀ {c c' i i'}, input c i = input c' i' → c = c' ∧ i = i'
  written_once : ∀ {c c' i i'}, output c i = output c' i' → c = c' ∧ i = i'
  ordered : ∀ {c c' i i'}, output c i = input c' i' → time c < time c'

/-- **The norm of a circuit.** The function `f` reads only the inputs of the circuit, and `H` only its outputs. The
power of 2 makes up for the sums of squares, which run over all bits. -/
theorem IsAcyclic.sq_le {input output : C → β → Seg} {time : C → ℕ} (h : IsAcyclic input output time)
    (M : C → Matrix (β → Bool) (β → Bool) ℝ) (D : Finset C) {f H : (Seg → Bool) → ℝ}
    (source : DependsOn f {s | ∀ c, s ∉ Set.range (output c)})
    (sink : DependsOn H {s | ∀ c ∈ D, s ∉ Set.range (input c)}) :
    ((2 ^ Fintype.card β) ^ #D *
        ∑ u, f u * (∏ c ∈ D, M c (fun i => u (output c i)) fun i => u (input c i)) * H u) ^ 2 ≤
      (∏ c ∈ D, (M c).opNorm) ^ 2 * (∑ u, f u ^ 2) * ∑ u, H u ^ 2 := by
  have := Classical.decEq C
  induction D using Finset.induction_on_max_value time generalizing H with
  | empty => simpa using sum_mul_sq_le_sq_mul_sq univ f H
  | insert c D new last ih =>
    have hin : (input c).Injective := fun _ _ e => (h.read_once e).2
    have hout : (output c).Injective := fun _ _ e => (h.written_once e).2
    replace ih := ih (H := fun u => ∑ y, M c y (fun i => u (input c i)) * H (extend (output c) y u))
      fun u u' same => sum_congr rfl fun y _ => by
        rw [funext fun i => same (input c i) fun d hd ⟨j, e⟩ => new ((h.read_once e).1 ▸ hd),
          sink fun s hs => extend_congr hout y (same s fun d hd => hs d (mem_insert_of_mem hd))]
    have gate := sum_gate_le hin hout (M c) fun u u' same => sink fun s hs => same s (hs c (mem_insert_self ..))
    refine le_of_eq_of_le (congrArg (· ^ 2) ?_)
      (ih.trans ((mul_le_mul_of_nonneg_left gate (by positivity)).trans_eq (by rw [prod_insert new]; ring)))
    -- Nothing but `H` and the gate itself sees the outputs of the last gate.
    rw [card_insert_of_notMem new, pow_succ, mul_assoc, ← sum_resample hout]
    refine congrArg _ (sum_congr rfl fun u _ => ?_)
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    have read {d} (hd : time d ≤ time c) (j) : extend (output c) y u (input d j) = u (input d j) :=
      extend_apply' _ _ _ fun ⟨_, e⟩ => (h.ordered e).not_ge hd
    have written {d} (hd : d ∈ D) (j) : extend (output c) y u (output d j) = u (output d j) :=
      extend_apply' _ _ _ fun ⟨_, e⟩ => new ((h.written_once e).1 ▸ hd)
    rw [prod_insert new, source (y := u) fun s hs => extend_apply' _ _ _ (hs c),
      prod_congr rfl fun d hd => congrArg₂ (M d) (funext (written hd)) (funext (read (last d hd)))]
    simp only [hout.extend_apply, read le_rfl]
    ring

end ThresholdCircuits
