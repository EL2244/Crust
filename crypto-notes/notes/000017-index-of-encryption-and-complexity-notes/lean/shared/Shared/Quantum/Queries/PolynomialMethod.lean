import Shared.Quantum.Queries.Basic
import Shared.Quantum.Queries.Degree
import Shared.Probability.Independence
import Shared.Probability.Fourier.Degree

/-! # The polynomial method

The usual oracles have degree 1 in their tables. So after `q` queries the state has degree `q` and the probabilities have
degree `2q` (Beals, Buhrman, Cleve, Mosca and de Wolf). It follows that `2q`-wise independence is as good as full independence
(Zhandry). -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset
open scoped Kronecker
variable {Ω X Z Q R Out In : Type} {Y : X → Type} {table : Ω → ∀ x, Y x} {d : ℕ}

/-! ## The degrees of the oracles -/

section Oracles
variable [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [Fintype Q] [Fintype R]

/-- The most general query: controlled on the position `x`, an operator that depends only on `x` and the entry there. -/
theorem degreeIn_controlled (table : Ω → ∀ x, Y x) (U : ∀ x, Y x → Op R) :
    DegreeIn table 1 fun ω => controlled fun x => U x (table ω x) :=
  .matrix fun p q => .entry p.1 fun y => if p.1 = q.1 then U p.1 y p.2 q.2 else 0

theorem degreeIn_standardOracle [AddCommGroup Z] (H : Ω → X → Z) : DegreeIn H 1 fun ω => standardOracle (H ω) :=
  .matrix fun p q => .entry (table := H) q.1 fun y => if p = (q.1, q.2 + y) then 1 else 0

theorem degreeIn_phaseOracle (H : Ω → X → Bool) : DegreeIn H 1 fun ω => phaseOracle (H ω) :=
  .matrix fun p q => .entry (table := H) p.1 fun y => if p = q then (if p.2 && y then -1 else 1) else 0

theorem degreeIn_inPlaceOracle (π : Ω → Equiv.Perm X) : DegreeIn (fun ω => ⇑(π ω)) 1 fun ω => inPlaceOracle (π ω) :=
  .matrix fun p q => .entry (table := fun ω => ⇑(π ω)) q fun y => if p = y then 1 else 0

/-- Queries in both directions have degree 1 in the forward table, since π⁻¹ y = x says that π x = y. -/
theorem degreeIn_bothWays [AddCommGroup Z] (π : Ω → Equiv.Perm Z) :
    DegreeIn (fun ω => ⇑(π ω)) 1 fun ω => standardOracle (bothWays (π ω)) := by
  refine .matrix fun p q => ?_
  obtain ⟨⟨b, x⟩, y⟩ := q
  cases b
  · exact .entry (table := fun ω => ⇑(π ω)) x fun v => if p = ((false, x), y + v) then 1 else 0
  · refine (DegreeIn.entry (table := fun ω => ⇑(π ω)) (p.2 - y) fun v => if p.1 = (true, x) ∧ v = x then (1 : ℂ) else 0).congr
      fun ω => if_congr ?_ rfl rfl
    rw [← Equiv.eq_symm_apply, sub_eq_iff_eq_add']
    exact (Prod.ext_iff (x := p) (y := ((true, x), y + (π ω).symm x))).symm

omit [Fintype X] [DecidableEq X] in
theorem DegreeIn.parallel {O : Ω → Op Q} (h : DegreeIn table d O) (p : ℕ) : DegreeIn table (p * d) fun ω => parallel p (O ω) :=
  .matrix fun r q => (DegreeIn.prod (s := univ) fun j _ => h.matrix_apply (r j) (q j)).mono (by simp)

omit [Fintype X] [DecidableEq X] in
theorem DegreeIn.either {O : Ω → Op Q} {P : Ω → Op R} (h : DegreeIn table d O) (h' : DegreeIn table d P) :
    DegreeIn table d fun ω => either (O ω) (P ω) := .matrix fun
  | .inl r, .inl q => h.matrix_apply r q
  | .inl _, .inr _ => .const 0
  | .inr _, .inl _ => .const 0
  | .inr r, .inr q => h'.matrix_apply r q

end Oracles

/-! ## The degrees of states and probabilities -/

variable [Fintype Q] [DecidableEq Q] {O : Ω → Op Q}

theorem DegreeIn.evolve {U : ℕ → Ω → Op Q} (h : ∀ s, DegreeIn table d (U s)) :
    ∀ t, DegreeIn table (d * t) fun ω => evolve (U · ω) t
  | 0 => .const 1
  | t + 1 => ((h t).matrix_mul (DegreeIn.evolve h t)).mono (by rw [Nat.mul_succ, add_comm])

/-- Any operators with `t` queries between them. -/
theorem DegreeIn.evolve_queries {W : Type} [Fintype W] [DecidableEq W] (h : DegreeIn table d O) (U : ℕ → Op (Q × W)) (t : ℕ) :
    DegreeIn table (d * t) fun ω => Quantum.evolve (fun s => U s * O ω ⊗ₖ (1 : Op W)) t :=
  DegreeIn.evolve (U := fun s ω => U s * O ω ⊗ₖ (1 : Op W))
    (fun s => h.map (fun P => U s * P ⊗ₖ (1 : Op W)) fun _ _ => by rw [add_kronecker, Matrix.mul_add]) t

theorem DegreeIn.state (h : DegreeIn table d O) (A : QueryAlgorithm Q Out) (t : ℕ) :
    DegreeIn table (d * t) fun ω => A.state (O ω) t :=
  (h.evolve_queries A.step t).map (· *ᵥ A.start) fun _ _ => add_mulVec _ _ _

theorem DegreeIn.prob (h : DegreeIn table d O) (A : QueryAlgorithm Q Out) (E : Out → Prop) :
    DegreeIn table (2 * (d * A.queries)) fun ω => A.prob (O ω) E := (h.state A A.queries).outcomeProb _

/-- After `t` queries, the state has degree at most `t`. -/
theorem QueryAlgorithm.degreeIn_state (A : QueryAlgorithm Q Out) (h : DegreeIn table 1 O) (t : ℕ) :
    DegreeIn table t fun ω => A.state (O ω) t := (h.state A t).mono (by simp)

/-- **The polynomial method**: the probabilities of an algorithm with `q` queries have degree at most `2q`. -/
theorem QueryAlgorithm.degreeIn_prob (A : QueryAlgorithm Q Out) (h : DegreeIn table 1 O) (E : Out → Prop) :
    DegreeIn table (2 * A.queries) fun ω => A.prob (O ω) E := (h.prob A E).mono (by simp)

/-- If `c` entries of the table decide whether an output wins, then the probability of winning has degree `2q + c`. -/
theorem QueryAlgorithm.degreeIn_prob_verified (A : QueryAlgorithm Q Out) (h : DegreeIn table 1 O) {E : Ω → Out → Prop} {c : ℕ}
    (hE : ∀ o, ∃ S : Finset X, S.card ≤ c ∧ ReadsOnly table S (E · o)) :
    DegreeIn table (2 * A.queries + c) fun ω => A.prob (O ω) (E ω) := by
  classical
  refine .sum fun z _ => ?_
  obtain ⟨S, hS, hE⟩ := hE (A.output z)
  have wins : DegreeIn table c fun ω => if E ω (A.output z) then (1 : ℝ) else 0 :=
    .reads S hS fun ω ω' e => congrArg (fun p : Prop => if p then (1 : ℝ) else 0) (hE ω ω' e)
  exact (((A.degreeIn_state h A.queries).apply z).norm_sq.mul wins).congr fun ω => by simp

theorem QueryChannel.degreeIn_isometry [Fintype In] [DecidableEq In] [Fintype Out] (A : QueryChannel Q In Out)
    (h : DegreeIn table 1 O) : DegreeIn table A.queries fun ω => A.isometry (O ω) :=
  ((h.evolve_queries A.step A.queries).map (fun U => A.finish * U * A.prepare) fun _ _ => by
    rw [Matrix.mul_add, Matrix.add_mul]).mono (by simp)

/-- An algorithm with a quantum input adds `2q` to the degree of a density matrix. -/
theorem QueryChannel.degreeIn_run [Fintype In] [DecidableEq In] [Fintype Out] (A : QueryChannel Q In Out)
    (h : DegreeIn table 1 O) {ρ : Ω → Op In} (hρ : DegreeIn table d ρ) :
    DegreeIn table (2 * A.queries + d) fun ω => A.run (O ω) (ρ ω) :=
  ((((A.degreeIn_isometry h).matrix_mul hρ).matrix_mul (A.degreeIn_isometry h).conjTranspose).map traceRight fun _ _ => by
    ext; exact sum_add_distrib).mono (by omega)

/-! ## On the Boolean cube -/

/-- On the cube, the Fourier coefficients above the degree vanish. -/
theorem DegreeIn.cube [Fintype X] {B : Type} [BitType B] [Finite B] [Nonempty B] {f : (X → B) → ℝ}
    (h : DegreeIn (fun x : X → B => x) d f) : Cube.DegreeLE f d := by
  induction h with
  | reads S hS h => exact Cube.degreeLE_of_dependsOn h hS
  | add _ _ h h' => exact h.add h'

theorem QueryAlgorithm.degreeLE_phaseOracle [Fintype X] [DecidableEq X] (A : QueryAlgorithm (X × Bool) Out) (E : Out → Prop) :
    Cube.DegreeLE (fun x => A.prob (phaseOracle x) E) (2 * A.queries) :=
  (A.degreeIn_prob (degreeIn_phaseOracle fun x => x) E).cube

theorem QueryAlgorithm.degreeLE_standardOracle [Fintype X] [DecidableEq X] (A : QueryAlgorithm (X × ZMod 2) Out)
    (E : Out → Prop) : Cube.DegreeLE (fun x => A.prob (standardOracle x) E) (2 * A.queries) :=
  (A.degreeIn_prob (degreeIn_standardOracle fun x => x) E).cube

/-! ## Limited independence -/

namespace QueryAlgorithm
variable [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [AddCommGroup Z]

/-- `q` queries cannot distinguish two random functions whose values at any `2q` points have the same distribution. -/
theorem ex_prob_eq_of_marginals (A : QueryAlgorithm (X × Z) Out) {μ ν : Law (X → Z)}
    (same : ∀ S : Finset X, S.card ≤ 2 * A.queries → (μ.map fun H (x : S) => H x) = ν.map fun H (x : S) => H x)
    (E : Out → Prop) : (μ.ex fun H => A.prob (standardOracle H) E) = ν.ex fun H => A.prob (standardOracle H) E :=
  (A.degreeIn_prob (degreeIn_standardOracle fun H => H) E).ex_eq same

/-- **Zhandry's theorem**: to an algorithm with `q` queries, a `2q`-wise independent function is a random function. -/
theorem ex_prob_of_kWiseUniform (A : QueryAlgorithm (X × Z) Out) {μ : Law (X → Z)} (h : μ.KWiseUniform (2 * A.queries))
    (E : Out → Prop) :
    (μ.ex fun H => A.prob (standardOracle H) E) = (unif (X → Z)).ex fun H => A.prob (standardOracle H) E :=
  A.ex_prob_eq_of_marginals (fun S hS => (h S hS).trans (Law.kWiseUniform_unif _ S hS).symm) E

/-- The same for permutations, with queries in both directions. -/
theorem ex_prob_bothWays_eq_of_marginals (A : QueryAlgorithm ((Bool × Z) × Z) Out) {μ ν : Law (Equiv.Perm Z)}
    (same : ∀ S : Finset Z, S.card ≤ 2 * A.queries → (μ.map fun π (x : S) => π x) = ν.map fun π (x : S) => π x)
    (E : Out → Prop) :
    (μ.ex fun π => A.prob (standardOracle (bothWays π)) E) = ν.ex fun π => A.prob (standardOracle (bothWays π)) E :=
  (A.degreeIn_prob (degreeIn_bothWays fun π => π) E).ex_eq same

end QueryAlgorithm

end Shared.Quantum
