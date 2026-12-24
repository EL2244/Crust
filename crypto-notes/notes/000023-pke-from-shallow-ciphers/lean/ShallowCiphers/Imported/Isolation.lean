import ShallowCiphers.Background.Depth
import Foundations.Prob.Isolation

/-! # The isolation lemma of Valiant and Vazirani

Random affine equations often leave exactly one point of a nonempty set, and so an odd number of them. The lemma is proved
in the library `Foundations`. -/

noncomputable section
namespace ShallowCiphers
open Complexity Cryptography

variable {v : ℕ}

/-- A system of v + 1 affine equations a · x = b in v variables. -/
abbrev Equations (v : ℕ) : Type := Fin (v + 1) → Str v × F2

/-- The table that marks the solutions of the equations. -/
def solutions (h : Equations v) : Table v := fun x => ∏ i, ((h i).1 ⬝ᵥ x + (h i).2 + 1)

theorem hasDepth_solutions : HasDepth (fun p : Equations v × Str v => solutions p.1 p.2) (2 * v.log2 + 4) := by
  have few : v < 2 ^ (v.log2 + 1) := Nat.lt_log2_self
  have linear (i) : HasDepth (fun p : Equations v × Str v => (p.1 i).1 ⬝ᵥ p.2) (0 + 1 + (v.log2 + 1)) :=
    .sum (by simpa using few.le) fun j => .gate (· * ·) (.of_proj (by fun_prop)) (.of_proj (by fun_prop))
  exact (HasDepth.prod (d := 0 + 1 + (v.log2 + 1) + 1) (k := v.log2 + 1) (by simpa using few) fun i =>
    HasDepth.gate (g := fun p : Equations v × Str v => (p.1 i).2) (· + · + 1) (linear i)
      (.of_proj (by fun_prop))).mono (by omega)

/-- **Lemma 9.7.** If W marks any points at all, then often an odd number of them are solutions. -/
theorem isolation (v : ℕ) : ∃ D : Law (Equations v), ∀ W : Table v, W ≠ 0 →
    1 / (8 * (v + 1) : ℝ) ≤ D.pr fun h => W ⬝ᵥ solutions h = 1 := by
  obtain ⟨Ω, _, _, h, isolates⟩ := Pke.exists_isolation (Str v)
  have := Fintype.ofFinite Ω
  have length : Pke.len (Str v) = v := by simp
  have row : Fin (v + 1) ≃ Fin (Pke.len (Str v) + 1) := finCongr (by rw [length])
  let equations (ω : Ω) : Equations v := fun i => (fun j => h ω (row i) (some ⟨j, ()⟩), h ω (row i) none)
  have same (ω : Ω) (x : Str v) : solutions (equations ω) x = Pke.zeroSet (h ω) x := by
    refine Fintype.prod_equiv row _ _ fun i => ?_
    rw [Pke.affForm_eq, add_comm _ 1, add_comm (_ ⬝ᵥ _), add_right_inj, add_right_inj]
    exact Fintype.sum_equiv (κ := Pke.Idx (Str v)) (Equiv.sigmaPUnit (Fin v)).symm _ _ fun _ => rfl
  refine ⟨law equations, fun W nonzero => ?_⟩
  obtain ⟨x, marked⟩ := Function.ne_iff.1 nonzero
  have count (ω : Ω) : W ⬝ᵥ solutions (equations ω) = ∑ x with W x = 1, Pke.zeroSet (h ω) x := by
    simpa only [dotProduct, same, smul_eq_mul] using F2.sum_smul_eq Finset.univ W (Pke.zeroSet (h ω))
  have often := isolates (Finset.univ.filter (W · = 1)) ⟨x, by simpa using F2.eq_one_of_ne_zero marked⟩
  rw [Pke.pr_unif] at often
  simpa only [pr_law, count, pr_unif, length] using often

end ShallowCiphers
