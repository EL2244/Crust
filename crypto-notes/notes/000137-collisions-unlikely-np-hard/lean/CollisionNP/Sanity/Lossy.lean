import CollisionNP.Sanity.Basic

/-!
# A textbook security proof is a black-box reduction

A lossy function, followed by a random linear map, is collision resistant. The reduction is given a circuit, chooses the
linear map with its coins, and asks the attacker for a collision. If the circuit is injective, the collision must come from
the linear map. If the circuit has few values, the linear map is probably injective on them, and the collision comes from the
circuit.

This reduction needs both its coins and its oracle, and it fits the model. Nothing in this file is used in the proofs.
-/

noncomputable section

namespace CollisionNP.Sanity.Lossy

open Complexity Finset
open scoped Matrix

/-- A circuit with `n + 1` inputs and `m` outputs. -/
abbrev Instance : Type := Σ n m : ℕ, Netlist (Fin (n + 1)) (Fin m)

/-- Is a circuit injective, or has it very few values? -/
def problem : PromiseProblem Instance where
  yes := {C | Function.Injective C.2.2.run}
  no := {C | ¬Function.Injective C.2.2.run ∧ 3 * #(univ.image C.2.2.run) ^ 2 ≤ 2 ^ C.1}
  disjoint _ injective lossy := lossy.1 injective

/-- Both kinds of circuit exist. -/
theorem problem_nonempty : problem.yes.Nonempty ∧ problem.no.Nonempty := by
  refine ⟨⟨⟨0, 1, 0, Fin.elim0, Fin.elim0, Fin.elim0, fun _ => .inl 0⟩, fun x y same => funext fun i => ?_⟩,
    ⟨⟨2, 0, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0⟩, fun injective => ?_, ?_⟩⟩
  · exact Subsingleton.elim (α := Fin 1) 0 i ▸ congrFun same 0
  · exact absurd (congrFun (injective (a₁ := 0) (a₂ := 1) (Subsingleton.elim (α := Str 0) _ _)) 0) (by decide)
  · exact (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left ((card_le_univ _).trans_eq (card_strings 0)) 2)).trans (by decide)

/-- The first `n m` coins, as a matrix. -/
def coinMatrix (n m : ℕ) (ρ : List Bool) : Matrix (Fin n) (Fin m) F2 :=
  .of fun i j => if ρ.getD (finProdFinEquiv (i, j)).val false then 1 else 0

/-- A key is a circuit and a string of coins. The hash function is the circuit, followed by the matrix of the coins. -/
def family : HashFamily (Instance × List Bool) where
  inputs k := k.1.1 + 1
  outputs k := k.1.1
  hash k x := coinMatrix k.1.1 k.1.2.1 k.2 *ᵥ k.1.2.2.run x
  compresses _ := Nat.lt_succ_self _
  inputs_polyTime := by polytime
  hash_polyTime := by unfold coinMatrix; polytime

/-- Ask for a collision, and accept if the circuit alone tells its two inputs apart. -/
def reduction : Reduction Instance (Instance × List Bool) Answer where
  coins C := C.1 * C.2.1
  algorithm.rounds _ := 1
  algorithm.query key _ := key
  algorithm.output key answers := decide (key.1.2.2.run (fun i => ((answers.getD 0 []).getD 0 []).getD i 0) ≠
    key.1.2.2.run fun i => ((answers.getD 0 []).getD 1 []).getD i 0)
  coins_polyTime := by polytime
  algorithm_polyTime := ⟨by polytime, by polytime, by polytime, 1, fun _ _ _ => by simp⟩

/-- Uniform coins give a uniform matrix. -/
theorem pr_coinMatrix (n m : ℕ) (E : Matrix (Fin n) (Fin m) F2 → Prop) :
    ((unif (Fin (n * m) → Bool)).pr fun ρ => E (coinMatrix n m (List.ofFn ρ))) =
      (unif (Matrix (Fin n) (Fin m) F2)).pr E := by
  let entries : (Fin n × Fin m → Bool) ≃ Matrix (Fin n) (Fin m) F2 :=
    (Equiv.piCongrRight fun _ => bitEquiv).trans ((Equiv.curry ..).trans Matrix.of)
  rw [← pr_unif_equiv entries, ← coinProb_eq_pr (n * m) fun ρ => E (coinMatrix n m ρ)]
  exact coinProb_select (fun p : Fin n × Fin m => (finProdFinEquiv p).val)
    (Fin.val_injective.comp finProdFinEquiv.injective) (fun p => (finProdFinEquiv p).2) fun r => E (entries r)

/-- A uniform matrix is probably injective on a small set. -/
theorem pr_not_injOn_le {n m : ℕ} (S : Finset (Str m)) :
    ((unif (Matrix (Fin n) (Fin m) F2)).pr fun A => ¬Set.InjOn A.mulVec S) ≤ #S ^ 2 / 2 ^ n := calc
  _ ≤ (unif (Matrix (Fin n) (Fin m) F2)).pr fun A => ∃ p ∈ S.offDiag, A *ᵥ p.1 = A *ᵥ p.2 :=
    Law.pr_mono _ fun _ => not_imp_comm.1 fun none u hu v hv same =>
      not_not.1 fun ne => none ⟨(u, v), mem_offDiag.2 ⟨hu, hv, ne⟩, same⟩
  _ ≤ #S.offDiag * (1 / 2 ^ n) := Law.pr_exists_mem_le_card_mul _ _ fun p hp =>
    (isUniversalHash_mulVec (m := Fin n) p.1 p.2 (mem_offDiag.1 hp).2.2).trans_eq (by simp)
  _ ≤ _ := by
    rw [mul_one_div, offDiag_card, sq]
    gcongr
    exact_mod_cast Nat.sub_le ..

/-- What the reduction does when its oracle is an attacker. -/
theorem exists_collision {O : Instance × List Bool → Answer} (broken : family.BrokenBy O) (C : Instance) (ρ : List Bool) :
    ∃ x y, x ≠ y ∧ coinMatrix C.1 C.2.1 ρ *ᵥ C.2.2.run x = coinMatrix C.1 C.2.1 ρ *ᵥ C.2.2.run y ∧
      reduction.algorithm.run O (C, ρ) = decide (C.2.2.run x ≠ C.2.2.run y) := by
  obtain ⟨x, y, eq, ne, same⟩ :=
    (isCollision_two (f := fun x => coinMatrix C.1 C.2.1 ρ *ᵥ C.2.2.run x)).1 (broken (C, ρ))
  let read (w : List F2) : Str (C.1 + 1) := fun i => w.getD i 0
  have back (z : Str (C.1 + 1)) : read (List.ofFn z) = z := funext fun i => by simp [read, i.is_le, -List.ofFn_succ]
  refine ⟨x, y, ne, same, ?_⟩
  show decide (C.2.2.run (read ((O (C, ρ)).getD 0 [])) ≠ C.2.2.run (read ((O (C, ρ)).getD 1 []))) = _
  simp only [eq, answer, List.map_cons, List.getD_cons_zero, List.getD_cons_succ, back]

/-- **Telling injective circuits from lossy ones reduces to breaking one hash family.** -/
theorem reduces : BlackBoxReduces problem family.BrokenBy := by
  refine ⟨reduction, fun O broken => ⟨fun C (injective : Function.Injective C.2.2.run) => ?_, fun C ⟨_, few⟩ => ?_⟩⟩
  · show ((unif (Fin (C.1 * C.2.1) → Bool)).pr fun ρ => reduction.algorithm.run O (C, List.ofFn ρ) = false) ≤ _
    refine (Law.pr_eq_zero_iff.2 fun ρ _ => ?_).trans_le (by norm_num)
    obtain ⟨x, y, ne, -, verdict⟩ := exists_collision broken C (List.ofFn ρ)
    simp [verdict, injective.ne ne]
  · show ((unif (Fin (C.1 * C.2.1) → Bool)).pr fun ρ => reduction.algorithm.run O (C, List.ofFn ρ) = true) ≤ _
    let values := univ.image C.2.2.run
    have unlikely := (pr_coinMatrix C.1 C.2.1 _).trans_le (pr_not_injOn_le values)
    refine le_trans (Law.pr_mono _ fun ρ accepts injective => ?_) (unlikely.trans ?_)
    · obtain ⟨x, y, -, same, verdict⟩ := exists_collision broken C (List.ofFn ρ)
      exact of_decide_eq_true (verdict.symm.trans accepts) (injective (by simp [values]) (by simp [values]) same)
    · have : (3 * #values ^ 2 : ℝ) ≤ 2 ^ C.1 := by exact_mod_cast few
      exact (div_le_iff₀ (by positivity)).2 (by linarith)

/-- So the barrier applies to it. -/
theorem inAMAndCoAM : InAMAndCoAM problem := (hash_family_barrier _ family _ _ reduces).1

end CollisionNP.Sanity.Lossy
