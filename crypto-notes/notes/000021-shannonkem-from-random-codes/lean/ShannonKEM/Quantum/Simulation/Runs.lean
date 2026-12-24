import ShannonKEM.Quantum.Simulation.LockStep
import ShannonKEM.Quantum.Simulation.SolverProgram
/-!
# Many runs

A batch consists of copies of the attacker in lock step, with the solver's subroutines in place of their
queries. So a solver that makes `N` runs in batches is a quantum program with the gates of `N` runs and the
depth of one, and the assumption applies to it.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation
open Classical Sum Function
set_option exponentiation.threshold 600
variable {I : QuantumInterface} {B In : Type} [∀ k, Fintype (I.Query k)] [∀ k, Fintype (I.Answer k)] {ν : ℕ}

local instance : ∀ k, Fintype ((LockStep.interface I ν).Query k)
  | none => (inferInstance : Fintype (Fin ν × I.Query I.hash))
  | some p => (inferInstance : Fintype (I.Query p.2))

local instance : ∀ k, Fintype ((LockStep.interface I ν).Answer k)
  | none => (inferInstance : Fintype (Fin ν × I.Answer I.hash))
  | some p => (inferInstance : Fintype (I.Answer p.2))

/-- To supply a batch is to supply the single program that makes joint queries. -/
theorem CanSupplyBatch.canSupply {O : RunFunction → Bits B → I.Oracles} {x : RunFunction → Bits B → Bits In}
    {setup a A Lq : ℕ} (supply : CanSupplyBatch ν O x setup a A Lq) (positive : 0 < ν) :
    CanSupply (I := LockStep.interface I ν)
      (fun ω => LockStep.oracles fun i => O (ownFunction i ω) (commonInput ω))
      (fun ω (p : Fin ν × In) => x (ownFunction p.1 ω) (commonInput ω) p.2) (ν * setup) a (ν * A) Lq := by
  obtain ⟨K, prepare, input, evaluates, φ, gadget, signs⟩ := supply
  refine ⟨K, prepare, bitsOf_subset.2 fun p => input p.1 ⟨p.2, rfl⟩, ?_, ?_⟩
  · rintro (_ | ⟨i, k⟩)
    on_goal 2 => exact evaluates i k
    choose n cheap evaluates using (evaluates · I.hash)
    obtain ⟨most, total⟩ : ∃ most, Fintype.card (I.Query I.hash) + most + Fintype.card (I.Answer I.hash) =
        a * I.cost I.hash := ⟨a * I.cost I.hash - (Fintype.card (I.Query I.hash) +
      Fintype.card (I.Answer I.hash)), by have := cheap ⟨0, positive⟩; omega⟩
    refine ⟨ν * most, ?_, fun Ω π K' pulled _ sub _ known => (Known.family fun i =>
      (evaluates i Ω π K' pulled sub (known.comp (i, ·))).le (m := most) (by have := cheap i; omega)).le
      (by rw [Fintype.card_fin])⟩
    show Fintype.card (Fin ν × _) + _ + Fintype.card (Fin ν × _) ≤ a * (ν * I.cost I.hash)
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Nat.mul_left_comm, ← total, Nat.mul_add,
      Nat.mul_add]
  · refine ⟨_, (Gadget.within gadget (ι' := Fin ν × I.Query I.hash ⊕ Fin ν × I.Answer I.hash)
      (fun p => p.2.map (p.1, ·) (p.1, ·)) (by rintro ⟨_, _ | _⟩ ⟨_, _ | _⟩ <;> simp) id).signs
      ?_ le_rfl fun _ _ _ => rfl, fun ω q y => (signs ω _).trans ?_⟩
    · show _ ≤ _ - 2 * (Fintype.card (Fin ν × I.Answer I.hash) : ℝ)
      rw [Fintype.card_prod, Fintype.card_fin]
      push_cast
      linarith
    · exact (Fintype.sum_prod_type fun p : Fin ν × I.Answer I.hash => y p *
        O (ownFunction p.1 ω) (commonInput ω) I.hash (fun a => q (p.1, a)) p.2).symm

/-- If the assumption allows for `N` runs at these costs, then they do not help to decode. -/
theorem PerformsBatch.isHardInBatches [Fintype B] {test : Bits B → ℝ} {batch}
    (performs : PerformsBatch (ν := ν) batch test) (small : Fintype.card B ≤ 2 ^ 60) (positive : 0 < ν)
    {gates depth steps : ℝ} (hg : batch.gates ≤ ν * gates) (hd : batch.depth ≤ depth)
    (hs : batch.classicalCost ≤ ν * steps) {p : SD} {Ξ W maxDepth N : ℝ}
    (hard : p.IsQuantumHard Ξ W maxDepth) (labelled : N ≤ 2 ^ 396) (shallow : depth ≤ maxDepth)
    (product : N * gates * max depth (2 ^ 40) ≤ Ξ) (work : N * (steps + 5 * 2 ^ 66) ≤ W) :
    p.IsHardInBatches test ν N := by
  intro C cost
  obtain ⟨labels, count⟩ : ∃ labels : Finset Label, labels.card = 2 ^ 396 :=
    ⟨Finset.univ, by rw [Finset.card_univ, Fintype.card_pi_const, ZMod.card]⟩
  obtain ⟨M, k, few, g, d, s, G, mean, spec, -⟩ := performs.solver small positive C labels
    ((Nat.cast_le (α := ℝ)).1 (cost.trans (by rw [count]; push_cast; linarith)))
  generalize C.cost = c at cost few s
  have few : (k : ℝ) * ν ≤ N := by
    have : 2 ^ 66 * ((k : ℝ) * ν) ≤ c := by exact_mod_cast few
    linarith
  have total {n : ℕ} {each : ℝ} (h : n ≤ ν * each) : (k : ℝ) * n ≤ N * each := by
    have nonneg : 0 ≤ each := not_lt.1 fun negative =>
      (h.trans_lt (mul_neg_of_pos_of_neg (Nat.cast_pos.2 positive) negative)).not_ge (Nat.cast_nonneg n)
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k), mul_le_mul_of_nonneg_right few nonneg]
  have d : (M.depth : ℝ) ≤ depth := (Nat.cast_le.2 d).trans hd
  have g : (M.gates : ℝ) ≤ N * gates := le_trans (by exact_mod_cast g) (total hg)
  have s : (M.classicalCost : ℝ) ≤ k * batch.classicalCost + 5 * c := by exact_mod_cast s
  refine lt_of_eq_of_lt (congrArg p.success (funext fun x => funext fun e => ?_))
    (hard M (d.trans shallow) (le_trans ?_ product) (by linarith [total hs]))
  · simp only [spec]
    exact ((ex_part (a := 396) (b := 1204) (G · x e)).trans (mean x e)).symm
  · rw [Nat.cast_mul, Nat.cast_max]
    exact mul_le_mul g (max_le_max d (by norm_num)) (le_max_of_le_left (Nat.cast_nonneg _))
      ((Nat.cast_nonneg _).trans g)

/-- **If the assumption allows for `N` runs of the attacker, then they do not help to decode.** -/
theorem CanSupplyBatch.isHardInBatches [Finite I.Kind] [Fintype B] [Fintype In]
    {O : RunFunction → Bits B → I.Oracles} {x : RunFunction → Bits B → Bits In} {setup a A Lq : ℕ}
    (supply : CanSupplyBatch ν O x setup a A Lq) (positive : 0 < ν)
    (small : Fintype.card B ≤ 2 ^ 60 ∧ Fintype.card In ≤ 2 ^ 60) (slower : I.hashLayers = 194 ∧ 194 ≤ Lq)
    {E : QuantumProgram I In Unit} {r : Resources} (within : E.Within r)
    {p : SD} {Ξ W maxDepth N depth : ℝ} (hard : p.IsQuantumHard Ξ W maxDepth) (labelled : N ≤ 2 ^ 396)
    (deep : min (r.depth * Lq / 194) (r.plainGates + Lq * r.queries) ≤ depth) (shallow : depth ≤ maxDepth)
    (product : N * (r.plainGates + A * r.queries) * max depth (2 ^ 40) ≤ Ξ)
    (work : N * (r.steps + a * r.asked + 2 ^ 15 * A * r.queries + setup + 11 * 2 ^ 65) ≤ W) :
    p.IsHardInBatches (fun data => (unif RunFunction).ex fun F => E.accepts (O F data) (x F data)) ν N := by
  obtain ⟨together, layers⟩ := LockStep.program_within positive within
  obtain ⟨batch, spec, gates, steps, few, thin⟩ :=
    (supply.canSupply positive).program (slower.1.trans_le slower.2) together
  have performs : PerformsBatch batch fun data => (unif _).ex fun F => E.accepts (O F data) (x F data) := by
    refine ⟨fun F data b => E.prob (O F data) (x F data) fun _ => b, fun data b => ?_,
      fun ω y => (spec ω y).trans (LockStep.program_prob _ E _ y)⟩
    simp only [LockStep.prob_bit]
    split_ifs
    exacts [rfl, by rw [Law.ex_sub, Law.ex_const]]
  have inputs : Fintype.card (Fin ν × Fin 396 ⊕ B) + ν * setup + Fintype.card (Fin ν × In) ≤
      ν * setup + 2 ^ 65 * ν := by
    have := Nat.mul_le_mul_left ν small.2
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    linarith [small.1]
  replace steps := steps.trans (add_le_add (Nat.cast_le.2 inputs) le_rfl)
  rw [show (LockStep.interface I ν).hashLayers = 194 from slower.1] at thin
  push_cast at gates steps few thin layers
  exact performs.isHardInBatches small.1 positive (gates := r.plainGates + A * r.queries)
    (steps := r.steps + a * r.asked + 2 ^ 15 * A * r.queries + setup + 2 ^ 65) (by linarith)
    (le_trans (le_min (by linarith) (by linarith)) deep) (by linarith) hard labelled shallow product
    (by linarith)

end ShannonKEM.KEM.Simulation
