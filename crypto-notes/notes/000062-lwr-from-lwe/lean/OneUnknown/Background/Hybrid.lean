import OneUnknown.Background.Reductions

/-! # The hybrid argument -/

noncomputable section
namespace OneUnknown

variable {A Z : Type} [Data A] [Data Z] [Finite A] [Nonempty A] [Finite Z] [Nonempty Z] {q c : ℕ}

/-- A uniform public value `a`, with a draw from `μ a`. -/
def withPublic (μ : A → Law Z) : Law (A × Z) := do
  let a ← unif A
  let z ← μ a
  pure (a, z)

/-- If one draw from `μ a` looks uniform, then so do `l` independent draws. Program `j` puts its input in place `j`,
real draws before it and uniform ones after it. -/
theorem hybrid_argument (μ : A → Law Z) (l : ℕ) (real : Runs q (fun a => μ a) c)
    (random : Runs q (fun _ : A => unif Z) c) :
    Reduces (versusUniform (withPublic μ)) (versusUniform (withPublic fun a => (μ a).iid (Fin l))) ⟨q, l * c, 1, l⟩
      fun ε => l * ε := by
  let mixed (j : ℕ) (a : A) (i : Fin l) := if i < j then μ a else unif Z
  let embed (j : Fin l) (x : A × Z) := (Law.pi (Function.update (mixed j x.1) j (.pure x.2))).map (x.1, ·)
  let hybrid (j : ℕ) := withPublic fun a => .pi (mixed j a)
  have steps (j : Fin l) : Runs q (embed j) (l * c) := by
    refine ((Runs.pi (c := c) fun i => ?_).bind (Computes.input.fst.fst.pair Computes.input.snd).runs).mono (by simp)
    simp only [Function.update_apply, mixed]
    split_ifs
    · program; cost
    · exact (real.comp _ Computes.input.fst).mono (by simp)
    · exact (random.comp (α := A × Z) _ Computes.input.fst).mono (by simp)
  have embedded (j : Fin l) (κ : A → Law Z) :
      (withPublic κ).bind (embed j) = withPublic fun a => .pi (Function.update (mixed j a) j (κ a)) := by
    simp only [embed, Law.pi_update]
    exact Law.bind_congr (unif A) fun a =>
      Law.bind_comm (κ a) (.pi (mixed j a)) fun z others => .pure (a, Function.update others j z)
  have onReal (j : Fin l) : (withPublic μ).bind (embed j) = hybrid (j + 1) :=
    (embedded j _).trans (congrArg withPublic (funext fun a => congrArg Law.pi (funext fun i => by
      simp only [Function.update_apply, mixed]; grind)))
  have onRandom (j : Fin l) : (unif (A × Z)).bind (embed j) = hybrid j := by
    rw [unif_prod]
    exact (embedded j fun _ => unif Z).trans (congrArg withPublic (funext fun a => congrArg Law.pi (by simp [mixed])))
  refine ⟨fun j D x => (embed j x).bind D, fun j => (steps j).program.andThen .call, fun D ε h => ?_⟩
  have step {j : ℕ} (lt : j < l) : distinguish (hybrid (j + 1)) (hybrid j) D ≤ ε := by
    rw [← onReal ⟨j, lt⟩, ← onRandom ⟨j, lt⟩]
    exact h ⟨j, lt⟩
  have first : hybrid 0 = unif _ := by
    simp only [hybrid, mixed, Nat.not_lt_zero, ite_false, ← unif_pi]
    exact unif_prod.symm
  have last : hybrid l = withPublic fun a => (μ a).iid (Fin l) := by simp [hybrid, mixed]
  have chain := dist_le_range_sum_of_dist_le (f := fun j => ((hybrid j).bind D).mass true) (d := fun _ => ε) l
    fun lt => (dist_comm _ _).trans_le (step lt)
  rwa [dist_comm, first, last, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at chain

end OneUnknown
