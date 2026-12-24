import OneUnknown.Statements
import OneUnknown.Rounding.Repair

/-!
# Rounding costs one unknown (Theorems 3.4 and 5.1)

The reduction makes up the equation `⟨z, s⟩ + t = 1` for a uniform `z`, which defines the new unknown `t`. Then it
chooses the labels and repairs the matrix. The instance is exactly right, and the only loss is that `t` is not quite
uniform.
-/

noncomputable section
namespace OneUnknown
open Matrix

variable {n m q k p : ℕ} [NeZero q] [NeZero k] [NeZero p]

/-- The instance on which the reduction calls the solver. -/
def addUnknown (k p : ℕ) [NeZero p] (x : Samples (Fin m) (Fin n) q) :
    Law (Matrix (Fin m) (Fin (n + 1)) (ZMod q) × (Fin m → ZMod p)) := do
  let z ← unif (Fin n → ZMod q)
  repair k p z 1 x

/-- The secret of that instance, if the given one had the secret `s`. -/
def longerSecret (s : Fin n → ZMod q) : Law (Fin (n + 1) → ZMod q) := do
  let z ← unif (Fin n → ZMod q)
  pure (Fin.snoc s (1 - z ⬝ᵥ s))

theorem addUnknown_steps (hq : q = k * p) :
    Runs q (fun x : Samples (Fin m) (Fin n) q => addUnknown k p x) ((2 * m + 1) * (n + 3)) := by
  have := fact_le_of_eq_mul hq
  program; cost

omit [NeZero k] in
theorem addUnknown_random : (unif (Samples (Fin m) (Fin n) q)).bind (addUnknown k p) = unif _ :=
  (Law.bind_comm _ _ _).trans ((Law.bind_congr _ fun _ => repair_random isUnit_one).trans (Law.bind_const _ _))

theorem addUnknown_real (hq : q = k * p) (o : ℤ) (ψ : Law ℤ) (s : Fin n → ZMod q) :
    (samples ((modulo q (convolution (roundingError k p o) ψ)).iid (Fin m)) s).bind (addUnknown k p) =
      (longerSecret s).bind (rounded p o ((modulo q ψ).iid (Fin m))) :=
  (Law.bind_comm _ _ _).trans
    (Law.bind_congr (unif _) fun z => repair_real hq o ψ isUnit_one (add_sub_cancel (z ⬝ᵥ s) 1))

/-- The new unknown is uniform unless no entry of `s` is a unit. -/
theorem longerSecret_close : Close (ν q ^ n) ((unif (Fin n → ZMod q)).bind longerSecret) (unif _) := by
  rw [unif_snoc, ← pr_unif_not_hasUnit]
  refine .of_bad _ fun s unit => Law.ext' fun F => ?_
  exact ((not_not.1 unit).ex_dotProduct fun y => F (Fin.snoc s (1 - y))).trans (ex_sub_left 1 fun t => F (Fin.snoc s t))

/-- Theorem 5.1, for search as well as decision. -/
theorem one_more_unknown (hq : q = k * p) (o : ℤ) (ψ : Law ℤ) :
    ReducesBoth (unif (Fin n → ZMod q)) (samples ((modulo q (convolution (roundingError k p o) ψ)).iid (Fin m)))
      (unif (Fin (n + 1) → ZMod q)) (rounded p o ((modulo q ψ).iid (Fin m))) q ((2 * m + 1) * (n + 3)) (ν q ^ n) where
  decision := by
    refine (Reduces.of_close (δ := ν q ^ n) (addUnknown k p) (addUnknown_steps hq) ?_
      (.of_eq addUnknown_random le_rfl)).mono le_rfl fun _ => (add_zero _).le
    simp only [Law.bind_bind, addUnknown_real hq]
    exact longerSecret_close.bind_left _
  search := by
    refine .intro (fun D x => ((addUnknown k p x).bind D).map Fin.init) (by program [addUnknown_steps hq]; cost)
      fun D ε h => ?_
    let success s' := ((rounded p o ((modulo q ψ).iid (Fin m)) s').bind D).mass s'
    have near : |𝔼 s : _, (longerSecret s).ex success - 𝔼 s' : _, success s'| ≤ ν q ^ n :=
      longerSecret_close.abs_ex_sub_le (fun _ => Law.mass_nonneg _ _) fun _ => Law.mass_le_one _ _
    have found : 𝔼 s : _, (longerSecret s).ex success ≤ ε := by
      refine le_trans (Law.ex_mono _ fun s => ?_) h
      rw [← Law.bind_map, ← Law.bind_bind, addUnknown_real hq]
      exact Law.ex_mono (unif _) fun z => mass_le_mass_map ((rounded p o _ _).bind D) Fin.init (Fin.init_snoc ..)
    exact (sub_le_iff_le_add'.1 (abs_sub_le_iff.1 near).2).trans (add_le_add found le_rfl)

/-- **Theorem 5.1.** -/
theorem noise_then_rounding : NoiseThenRounding := by
  intro n m q k p _ _ _ o ψ hq
  rw [LWE_eq, roundedLWE_eq]
  exact (one_more_unknown hq o ψ).decision

/-- The case with no added error. -/
theorem rounding_alone (hq : q = k * p) (o : ℤ) :
    ReducesBoth (unif (Fin n → ZMod q)) (samples ((modulo q (roundingError k p o)).iid (Fin m)))
      (unif (Fin (n + 1) → ZMod q)) (rounded p o (.pure (0 : Fin m → ZMod q))) q ((2 * m + 1) * (n + 3)) (ν q ^ n) := by
  simpa only [convolution_zero, iid_modulo_zero] using one_more_unknown (n := n) (m := m) hq o (.pure 0)

/-- **Theorem 3.4.** -/
theorem rounding : Rounding := by
  intro n m q k p _ _ _ o hq
  simp only [LWE_eq, searchLWE_eq, LWR_eq hq, searchLWR_eq]
  exact ⟨(rounding_alone hq o).decision, (rounding_alone hq o).search⟩

end OneUnknown
