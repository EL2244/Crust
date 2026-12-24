import EKEM.FourCodes.Finish
import EKEM.FourCodes.Solver
import EKEM.Sanity.Machine
import EKEM.Scheme.Lists

/-! # The problem has instances, guessing does not solve it, and a table does -/

noncomputable section
namespace EKEM
open Problem Finish

/-- The codes of the instances are exactly the self-orthogonal ones of the stated size. (A law is never empty.) -/
theorem instances_exist (Y : Code (12629 + 3293)) :
    Y ∈ (randomCode (12629 + 3293) 6361).support ↔ Y ≤ Y.dual ∧ Y.dim = 6361 :=
  mem_support_randomCode (by omega)

/-- The probability that a fixed mask solves an instance. -/
def guessSolves {n : ℕ} (μ' : Mask n) (ℓ k : ℕ) : ℝ :=
  (randomCode (n + ℓ) k).ex fun Y => (unif (Mask n)).pr fun μ => image μ'.applyFirst Y = image μ.applyFirst Y

/-- For a generic code, the masked code and the permutation determine the signs. So no fixed answer is often right. -/
theorem guessing_fails : ∀ μ' : Mask 12629, guessSolves μ' 3293 6361 ≤ 0.002 := by
  rw [show 12629 = n + 1 by rw [n_eq], ← ℓ_def, ← k_def]
  intro μ'
  classical
  obtain ⟨finish, -, finishes⟩ := exists_finish
  refine (Law.ex_le_add_pr (bad := (¬ Generic ·)) (c := 0.001) _ (by norm_num)
    (fun _ => Law.pr_le_one _ _) fun Y generic => ?_).trans
    (by linarith [pr_not_generic])
  let parts : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → Bool) ≃ Mask (n + 1) :=
    ⟨fun p => ⟨p.1, p.2⟩, fun μ => (μ.perm, μ.negates), fun _ => rfl, fun _ => rfl⟩
  rw [Law.pr, ← ex_unif_equiv parts, ex_unif_pair]
  refine Law.ex_le_const _ fun π => le_trans (Law.pr_mono _ (E' := (· = fun i : Fin (n + 1) =>
    decide (finish ((Y, image μ'.applyFirst Y), fun j => (π (position j), false)) (i.castAdd ℓ)).2))
      fun s same => ?_) ?_
  · rw [same, finishes Y _ _ (not_not.1 generic) fun _ _ => rfl]
    simp [links, parts]
  · rw [← Law.mass, mass_unif]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, one_div]
    exact (inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two (show 10 ≤ n + 1 by rw [n_eq]; omega))).trans
      (by norm_num)

theorem describeMask_injective {m : ℕ} : (describeMask (n := m)).Injective := fun μ ν h => by
  have each (i) := List.append_inj (eq_of_flatMap_eq h (by simp) i (List.mem_finRange i)) (by simp)
  have fits (i : Fin m) := i.2.trans_le (Nat.le_pow_clog one_lt_two m)
  exact Mask.ext (Equiv.ext fun i => Fin.ext (binary_inj (fits _) (fits _) (each i).1))
    (funext fun i => List.head_eq_of_cons_eq (each i).2)

/-- A result begins with the description of at most one mask. -/
theorem exists_guess (m : ℕ) (result : ℕ → Bool) :
    ∃ guess : Mask m, ∀ μ, first (describeMask μ).length result = describeMask μ → μ = guess := by
  by_cases h : ∃ μ : Mask m, first (describeMask μ).length result = describeMask μ
  · obtain ⟨guess, eq⟩ := h
    exact ⟨guess, fun μ eq' => describeMask_injective
      (eq'.symm.trans ((congrArg (first · result) (by simp [describeMask])).trans eq))⟩
  · exact ⟨default, fun μ eq => absurd ⟨μ, eq⟩ h⟩

theorem solves_le_of_blind {A : Program Empty} {m ℓ k T : ℕ} {ε : ℝ} (halts : A.CostsAtMost solverSteps T)
    (blind : ∀ H input, A.prob H input = A.prob H []) (rare : ∀ μ : Mask m, guessSolves μ ℓ k ≤ ε) :
      solves A m ℓ k ≤ ε := by
  simp only [solves, blind _ (_ ++ _), Law.ex_comm _ (randomOracle _)]
  refine Law.ex_le_const _ fun H => ?_
  obtain ⟨ν, law⟩ := Program.exists_law halts H []
  simp only [Program.prob, law, Law.pr, Law.ex_comm _ ν]
  refine Law.ex_le_const _ fun result => ?_
  obtain ⟨guess, only⟩ := exists_guess m result
  refine le_trans (Law.ex_mono _ fun Y => Law.pr_mono _ ?_) (rare guess)
  rintro μ ⟨_, ⟨μ', right, rfl⟩, written⟩
  exact only μ' written ▸ right

/-- A solver that pays no attention to the instance does not refute the assumption, however many steps it takes. -/
theorem blind_solver_fails {A : Program Empty} {T : ℕ} (halts : A.CostsAtMost solverSteps T)
    (blind : ∀ H input, A.prob H input = A.prob H []) : solves A 12629 3293 6361 ≤ 0.002 :=
  solves_le_of_blind halts blind guessing_fails

/-- In particular the assumption is true with the exponent 0, since one step does not pay for a line and its
execution. -/
theorem assumption_zero (c : Computer) : Assumption c 0 := fun A _ _ cost => by
  have halted : A.start = none := Option.eq_none_iff_forall_ne_some.2 fun l start => by
    obtain ⟨t, total, halts⟩ := cost
    obtain ⟨u, rfl, -⟩ := (start ▸ halts default).next
    have line := Finset.single_le_sum (f := fun l => solverSteps (A.instr l).operation) (by simp) (Finset.mem_univ l)
    have pos : 1 ≤ solverSteps (A.instr l).operation := by cases (A.instr l).operation <;> simp [solverSteps]
    omega
  exact (blind_solver_fails cost fun H input => funext fun S => by
    simp only [Program.prob, Program.probIn, halted, Program.probFrom_none]).trans_lt (by norm_num)

open Complexity in
/-- A table of all instances solves every one of them. -/
theorem exists_table_solver (c : Computer) {m ℓ k : ℕ} (room : 2 * k ≤ m + ℓ) (short : 12 * ((m + ℓ) * k) ≤ 2 ^ 64) :
    ∃ (A : Program Empty) (t : ℕ), c.Runs A ∧ A.QueriesFit (2 * maxQuery) ∧ A.CostsAtMost solverSteps t ∧
      solves A m ℓ k = 1 := by
  classical
  let answer (s : ℕ → Bool) : Mask m := Classical.epsilon fun μ' =>
    image μ'.applyFirst (readCode (m + ℓ) k s) = readCode (m + ℓ) k fun i => s (6 * ((m + ℓ) * k) + i)
  let table (x : Fin (12 * ((m + ℓ) * k)) → Bool) (j : Fin (m * (Nat.clog 2 m + 1))) : Bool :=
    padded (describeMask (answer (padded (.ofFn x)))) j
  have length (μ : Mask m) : (describeMask μ).length = m * (Nat.clog 2 m + 1) := by simp [describeMask]
  obtain ⟨A, runs, fits, costs, prob⟩ := (Samples.of_computes (c := c) (hash := Prod.fst)
    (table := fun k : Empty => k.elim) (u := Prod.snd) (.gates le_rfl (HasCirc.table table))).program short
  refine ⟨A, _, runs, fits, costs, ((randomCode _ k).ex_congr_support fun Y hY => ?_).trans (Law.ex_const _ 1)⟩
  refine (Law.ex_congr _ fun μ => (Law.ex_congr _ fun H => ?_).trans (Law.ex_const _ 1)).trans (Law.ex_const _ 1)
  have dim := ((mem_support_randomCode room).1 hY).2
  rw [prob H _ _ (by rintro _ ⟨μ', -, rfl⟩; exact (length μ').le)]
  refine ite_eq_left ⟨_, ⟨answer _, ?_, rfl⟩, [],
    (List.append_nil _).trans ((first_padded (length _)).symm.trans first_eq_ofFn)⟩
  · simp only [answer, ← first_eq_ofFn, Set.mem_ofPred_eq]
    rw [readCode_describe dim fun i lt => ?_, readCode_describe ((dim_image_applyFirst μ Y).trans dim) fun i lt => ?_]
    · exact Classical.epsilon_spec (p := fun μ' : Mask m => image μ'.applyFirst Y = image μ.applyFirst Y) ⟨μ, rfl⟩
    all_goals simp [padded_first, padded_append, length_describeCode, dim, lt]; omega

/-- So the assumption is false with a large enough exponent. -/
theorem exists_not_assumption (c : Computer) : ∃ P, ¬ Assumption c P := by
  obtain ⟨A, t, runs, fits, ⟨u, le, halts⟩, solved⟩ :=
    exists_table_solver c (m := 12629) (ℓ := 3293) (k := 6361) (by omega) (by norm_num)
  refine ⟨t, fun hard => ?_⟩
  have := hard A runs fits ⟨u, le.trans Nat.lt_two_pow_self.le, halts⟩
  norm_num [solved] at this

end EKEM
