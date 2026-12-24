import EarlyWarning.Security.Listing

/-!
# From a message-recovery attack to an algorithm that lists the secret

This is the middle step of Theorem 9.4(b). Run the attack with a uniform tag and a simulated `F`, and list its output and the
polynomials in its queries. Its view is correctly distributed until it asks for `F` at the secret.
-/

noncomputable section
namespace EarlyWarning

/-- A list whose elements hold one error for each index gives independent error vectors. -/
theorem randomList_map_errorVectors (ι : Type) [Finite ι] (v : ℕ) :
    ((randomList (ι → Error) v).map fun x i => errorVector (x.map (· i))) = (χ v).iid ι := by
  simp only [χ, randomList, law_map, Law.iid, ← law_pi_eq_pi, List.map_ofFn]
  exact (law_equiv (Equiv.piComm fun (_ : ι) (_ : Fin v) => Error) _).symm

variable {Coins : Type} {coins : Law Coins} {A : RecoveryAttack Coins}

/-- The instances of `messageRecovery` with `v` errors are the attempts of `KEM_v`. -/
theorem success_messageRecovery (v : ℕ) : (messageRecovery coins).success A v =
    (attemptCoins v).ex fun c => (unif Hashes).ex fun O =>
      coins.pr fun r => A (O, ((c.real O).pk, (c.real O).ct), r) = c.secret := by
  let Wins (c : AttemptCoins) (O : Hashes) (r : Coins) : Prop := A (O, ((c.real O).pk, (c.real O).ct), r) = c.secret
  have errors (O seed P r) : (randomList _ v).pr ((messageRecovery coins).Solves A (O, seed, P, r)) =
      ((χ v).iid (Fin J)).ex fun e => ((χ v).iid (Fin J)).pr fun f => Wins ⟨seed, e, P, f⟩ O r :=
    congrArg (·.pr fun x => Wins ⟨seed, x ∘ .inl, P, x ∘ .inr⟩ O r)
      ((randomList_map_errorVectors (Fin J ⊕ Fin J) v).trans (Law.pi_sumElim _))
  show ((unif Hashes).ex fun O => (unif Seed).ex fun seed => (unif Secret).ex fun P => coins.ex fun r =>
    (randomList _ v).pr ((messageRecovery coins).Solves A (O, seed, P, r))) =
      (attemptCoins v).ex fun c => (unif Hashes).ex fun O => coins.pr (Wins c O)
  clear_value Wins
  simp only [errors, attemptCoins, Law.ex_bind, Law.ex_map]
  -- The two sides draw the same things in different orders.
  simp only [Law.pr, Law.ex_comm (unif Hashes)]
  simp only [Law.ex_comm coins]
  simp only [Law.ex_comm (unif Secret)]

/-- A message-recovery attack gives a finder that is hardly slower, and succeeds at least as often. -/
theorem exists_finder {ops} {T : ℝ} (time : RunsWithHashes ops (fun O messages => coins.map fun c => A (O, messages, c)) T)
    (v : ℕ) : ∃ B : Finder, Samples ops B (T + 44 * 2 ^ 30) ∧ B.ListsAtMost (T + 1) ∧
      (messageRecovery coins).success A v ≤ B.finds v := by
  have nothing_fixed (O O₀ : Hashes) : O.fix O₀ ∅ ∅ = O := by simp [Hashes.fix]
  have simulator := time.simulator (wire := fun x : Shown => (x.1, x.2.1)) (by fun_prop) Classical.ofNonempty
    (seeds := ∅) (points := ∅) (m := 0) le_rfl le_rfl
  simp only [nothing_fixed, Nat.cast_zero, add_zero, size_secret] at simulator
  obtain ⟨S⟩ := simulator
  obtain ⟨B, samples, few, finds⟩ := S.exists_finder IsWiring.id v
  refine ⟨B, samples.mono (by push_cast; linarith), few, le_trans ?_ finds⟩
  rw [success_messageRecovery]
  refine Law.ex_mono _ fun c => ?_
  refine (c.ex_hash_last fun O p hash => coins.pr fun r => A (O, (p.1, p.2.1, hash.1), r) = p.2.2).trans_le ?_
  exact Law.ex_mono _ fun O => Law.ex_mono _ fun hash => S.pr_le O (c.point O) hash (shown (c.point O) hash) (· = (c.point O).2.2)

end EarlyWarning
