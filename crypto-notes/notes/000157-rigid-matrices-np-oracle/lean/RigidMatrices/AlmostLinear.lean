import RigidMatrices.AlmostLinear.Constraints
import RigidMatrices.AlmostLinear.Output
import RigidMatrices.Chain
import RigidMatrices.Chain.Compressible
import RigidMatrices.Prover
import RigidMatrices.Statements

/-!
# A verifier for almost linear rank

At the rank `N / 2 ^ O(√log N)`, one compression is enough. The proof holds a description of each matrix of a solution.
The verifier unpacks the few inputs, and checks everything else by sums of squares over the integers. The files in
`AlmostLinear/` show that more and more statements are `Verifiable`:

1. `SparseProducts`, `Products`: products of sparse matrices, and thin products in bulk;
2. `Dictionary`, `Applicable`: a sparse matrix times a thin one, which the prover compresses further;
3. `Traces`: the trace of a product of four described matrices;
4. `Norms`, `Carries`, `Runs`: the run of a straight-line program over the integers;
5. `Errors`, `Constraints`: that the described bits solve a system, since one such program checks all the constraints.

This file makes a verifier of the last, and applies the counting argument to it.
-/

noncomputable section

namespace RigidMatrices.AlmostLinear

open Complexity Filter

variable (p : ℕ) [Fact p.Prime]

/-- The oracle finds a solution, and the prover describes all its matrices. -/
theorem describes_solution : OrAborts (Hard p) fun x : Systems =>
    x.2.Satisfiable 0 → ∃ F : Descriptions p x, ∀ i, (x.2 i).Hold 0 (bitsOf F) := by
  have each : OrAborts (Hard p) fun y : Σ x : Systems, Fin (2 ^ margin x.1) → Stack (3 * margin x.1) x.1 =>
      ∀ a l, ∃ F : Description p y.1.1, ∀ u v, F.bits u v = y.2 a (l, u, v) := by
    refine .forall (.forall ?_)
    apply describes_bits _ (by checkable)
  refine .search (by checkable) (by checkable) (each.mono fun y found solves => ?_)
  choose F bits using found
  have same : bitsOf F = y.2 := funext fun a => funext fun x => bits a x.1 ..
  exact ⟨F, same ▸ solves⟩

/-- So for large `N`, it is verifiable that a system has a solution. -/
theorem verifiable_satisfiable :
    ∃ ν₀, Verifiable p (fun x : Systems => ν₀ ≤ x.1 ∧ x.2.Satisfiable 0) fun x => margin x.1 :=
  (verifiable_solution (p := p)).imp fun ν₀ solution =>
    .of_stronger (fun x => ∃ F : Descriptions p x, ν₀ ≤ x.1 ∧ ∀ i, (x.2 i).Hold 0 (bitsOf F)) (.guess solution)
      (fun _ ⟨_, large, solves⟩ => ⟨large, _, solves⟩)
      ((describes_solution p).mono fun _ describes ⟨large, satisfiable⟩ =>
        (describes satisfiable).imp fun _ => And.intro large)

/-- With `m = 2 ^ margin ν`, the verifier has the size of `m` matrices, and checks stacks of `m³` matrices. -/
def dimensions : Dimensions where
  m := margin
  μ ν := 3 * margin ν
  m_known := by checkable
  μ_known := by checkable
  μ_small := by checkable
  room _ := by omega

/-- **The verifier.** It needs no advice. -/
theorem exists_verifier : ∃ ν₀, Nonempty (Verifier (Hard p) 0 dimensions (a := fun _ => 0) fun ν _ => ν₀ ≤ ν) := by
  obtain ⟨ν₀, -, Accepts, small, sound, complete⟩ := verifiable_satisfiable p
  let system (x : Σ ν, Advice 0 ν × BitSystem (3 * margin ν) ν (2 ^ margin ν)) : Systems := ⟨x.1, x.2.2⟩
  have known : Accessible system := by checkable
  exact ⟨ν₀, ⟨{
    Accepts x := Accepts (system x)
    small := small.comp system known
    sound x _ accepts := (sound (system x) accepts).2
    complete := (complete.comp system known.of_polylog fun _ => rfl).mono fun _ => and_imp.1 }⟩⟩

/-- At the rank `r` and the sparsity `s`, some matrix of bits has no decomposition. -/
theorem eventually_not_decomposable :
    ∀ᶠ ν in atTop, ∃ M : BitMatrix ν, ¬Decomposable (2 ^ logRank ν) (2 ^ logSparsity ν) (zeroOne (ZMod p) M) := by
  filter_upwards [eventually_le_margin (n := fun ν => ν + 3 * p) (by checkable), eventually_mul_sqrt_le 12]
    with ν short large
  refine exists_not_decomposable (f := p) (by rw [ZMod.card]; exact Nat.lt_two_pow_self.le) ?_
  have sparse : 2 ^ logSparsity ν * (ν + p) ≤ 2 ^ logRank ν * (ν + p) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Nat.two_pos (Nat.div_le_self ..))
  have total : 2 ^ logRank ν * (ν + 3 * p) < 2 ^ ν := (Nat.mul_le_mul_left _ short).trans_lt <|
    Nat.pow_add .. ▸ Nat.pow_lt_pow_right (by omega) (by unfold logRank logRatio margin; omega)
  linarith

/-- Whether a matrix has a decomposition is an NP question. -/
theorem inNP_decomposable {Γ F : Type} [Context Γ] [Field F] [Finite F] {n r s : Γ → ℕ} {M : ∀ γ, Square (n γ) F}
    (hM : PolyAccessible M) (hn : PolyAccessible n) (order : PolySize n) (hr : PolyAccessible r) (rank : PolySize r)
    (hs : PolyAccessible s) : InNP fun γ => Decomposable (r γ) (s γ) (M γ) := by
  checkable

/-- So the oracle can tell whether a matrix is hard. -/
theorem refutable : Refutable (Hard p) := fun _ _ _ => by checkable [inNP_decomposable]

/-- By the counting argument, the prover aborts for all large `N`. -/
theorem aborts : ∃ ν₀, OrAborts (Hard p) fun ν : ℕ => ν < ν₀ := by
  obtain ⟨ν₁, ⟨V⟩⟩ := exists_verifier p
  have compress : OrAborts (Hard p) fun x : Σ ν, BitMatrix ν =>
      Decomposable (2 ^ logRank x.1) (2 ^ logSparsity x.1) (zeroOne (ZMod p) x.2) :=
    (decomposes (fun x : Σ ν, BitMatrix ν => zeroOne (ZMod p) x.2) fun _ => le_rfl).mono
      fun x decomposable => decomposable.mono (order_div_ratio x.1).le le_rfl
  have small := hasSize_decomposable (F := ZMod p) Nat.cast_zero (r := fun ν => 2 ^ logRank ν)
    (s := fun ν => 2 ^ logSparsity ν) (by checkable) (by checkable)
  obtain ⟨ν₂, aborts⟩ :=
    counting_argument V .const .const (fun _ => le_rfl) small compress (eventually_not_decomposable p)
  have unadvised := aborts.comp (fun ν : ℕ => ⟨ν, fun _ => .of fun _ _ => false⟩) (by checkable) fun _ => rfl
  exact ⟨ν₁ + ν₂, unadvised.mono fun ν (aborts : ν₂ ≤ ν → ¬ν₁ ≤ ν) => by omega⟩

end AlmostLinear

open AlmostLinear Complexity Filter in
/-- **Rigid matrices at almost linear rank.** On input `1 ^ n₀`, the algorithm runs the prover with `ν = log n₀`, and
outputs the matrix at which it aborts. -/
theorem rigid_at_almost_linear_rank : RigidAtAlmostLinearRank := by
  intro p _
  obtain ⟨ν₀, aborts⟩ := aborts p
  have fits (n : ℕ) : 2 ^ n.log2 ≤ n + 1 := Nat.log2_eq_log_two ▸ Nat.pow_log_le_add_one 2 n
  obtain ⟨A, algorithm, hard⟩ := aborts.algorithm (ν := Nat.log2) (refutable p)
    (PTime.polyTime (by ptime)) fits (fun _ M => M) (PTime.polyTime (by ptime))
  refine ⟨A, algorithm, ?_⟩
  obtain ⟨n₁, large⟩ : ∃ n₁, ∀ n₀ ≥ n₁, ν₀ + 10000 ≤ Nat.log2 n₀ := by
    generalize ν₀ + 10000 = ν
    exact ⟨2 ^ ν, fun _ le => (Nat.le_log2 ((Nat.two_pow_pos _).trans_le le).ne').2 le⟩
  filter_upwards [eventually_ge_atTop n₁] with n₀ le
  have := large n₀ le
  obtain ⟨above, below, incompressible⟩ := hard n₀ (by omega)
  exact rigid_of_hard (by omega) above below incompressible

end RigidMatrices
