import ThreeXors.IndependentFactors.Shifts.NoiseFactors.WeightedIdentity

/-! # The identity for the noise factors

Theorem 25.17. It follows from `weighted_identity` with all weights 1, once the tables at unassigned helper names are
added. -/

noncomputable section

namespace Pke.IndependentFactors.Lane.Print

open Pke.Keys Classical Setting

variable {X : Type} [Fintype X] [DecidableEq X] {T : Setting X} {s : ℕ} {ε : ℝ} (m : Print T s ε)

/-- H_g is its part at unassigned helper names plus side 0 of every name with the helper `g`. -/
private theorem H_eq (k c val g) : m.H k c g = k.2.2.2.2.2.2.1 g +
    ∑ n with T.nameFrame n = g, ∑ lam, m.comp k c val (.inr (.inr (n, lam, false))) := by
  rw [H, maskH, add_assoc, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun n _ => .trans ?_ Finset.sum_add_distrib.symm)
  cases n <;> rfl

/-- q_{l,e} is its part at unassigned helper names plus side 1 of every name of `l` with the mode `e`. -/
private theorem q_eq (k c val l e) : m.q k c val l e = k.2.2.2.2.2.2.2 (l, e) +
    ∑ n with T.lane n = l ∧ T.kind n = e, ∑ lam, m.comp k c val (.inr (.inr (n, lam, true))) :=
  congrArg _ (Finset.sum_congr rfl fun _ _ => Finset.sum_add_distrib.symm)

/-- **Theorem 25.17.** At the common zeros of the aggregates, the table that the reduction outputs is t_l + Σ f_{h(l,e)}
q_{l,e} + f_{g(l)} p_l + c_{v₀} ζ_l, for some t_l in the base space. -/
theorem identity (good : T.Good) (k : m.Key) {c rv tab val} (runs : Setting.Runs c rv (m.live k c) tab val)
    {ϱ₀ f : T.G → Table X} (hϱ : ∀ g, ϱ₀ g + ∑ ρ with T.rootFrame ρ = g, rv ρ ∈ T.S)
    (hf : ∀ g, f g = ϱ₀ g + ∑ ρ with T.rootFrame ρ = g, rv ρ + m.H k c g) (l : T.Ln) :
    ∃ t ∈ T.B l, BiasedNoise.zeros (m.letter k tab) * m.known k ϱ₀ l = BiasedNoise.zeros (m.letter k tab) *
      (t + ∑ e, f (T.helper l e) * m.q k c val l e + f (T.frame l) * m.w k l + c T.v₀ • m.z k l) := by
  -- the identity without the unassigned part of q_{l,e}, with that of H_g counted as known
  obtain ⟨t, ht, eq⟩ := m.weighted_identity k good (.one _) runs (B := T.B) (f := f)
    (F₀ := fun g => ϱ₀ g + k.2.2.2.2.2.2.1 g)
    (F := fun g => ϱ₀ g + ∑ ρ with T.rootFrame ρ = g, rv ρ + k.2.2.2.2.2.2.1 g)
    (fun g => by simp [Weights.one, add_right_comm]) (fun g => by rw [hf, m.H_eq k c val, ← add_assoc])
    (fun n t ht => (one_mul t).symm ▸ ht) (fun n lam y hy => by
      rw [show (Weights.one _).name n * y = y from one_mul y, add_mul]
      exact add_mem (good.S_cell n lam (Submodule.mul_mem_mul (hϱ _) hy))
        (good.idle_cell n lam (Submodule.mul_mem_mul (k.2.2.2.2.2.2.1 _).2 hy))) l
  -- the unassigned part of q_{l,e} times f_h is absorbed, except for its known product with that of H_h
  have idle (e) : (f (T.helper l e) + k.2.2.2.2.2.2.1 (T.helper l e)) * k.2.2.2.2.2.2.2 (l, e) ∈ T.B l := by
    have q₀ := (k.2.2.2.2.2.2.2 (l, e)).2
    rw [hf, m.H_eq k c val, add_assoc, add_right_comm (Subtype.val _), Table.add_self, zero_add, add_mul,
      Finset.sum_mul]
    refine add_mem (good.S_idle l e (Submodule.mul_mem_mul (hϱ _) q₀)) (sum_mem fun n hn => ?_)
    rw [Finset.sum_mul]
    exact sum_mem fun lam _ => good.cell_idle n lam l e (Finset.mem_filter.1 hn).2
      (Submodule.mul_mem_mul (m.comp_mem k good runs (.inr (.inr (n, lam, false)))) q₀)
  -- add these products to t_l
  refine ⟨_, add_mem ht (sum_mem (t := .univ) fun e _ => idle e), ?_⟩
  rw [sum_own] at eq
  simp only [free, Weights.name, Weights.one, Pi.one_apply, one_mul] at eq
  simp only [known, maskH, w, z, q_eq, add_mul (f _), mul_add (f _), Finset.sum_add_distrib]
  linear_combination eq -
    Table.add_self (BiasedNoise.zeros (m.letter k tab) * ∑ e, f (T.helper l e) * k.2.2.2.2.2.2.2 (l, e))

end Pke.IndependentFactors.Lane.Print
