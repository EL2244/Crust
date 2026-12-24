import AverageThreeSum.Cost.Lists
import AverageThreeSum.Method.Listing

/-! # The two kinds of algorithm for random inputs, with their costs -/

noncomputable section
namespace AverageThreeSum
open MerklePuzzles Filter
open scoped BigOperators

variable [Scale] [Model] {C : Type} [Fintype C] {E J P : ℕ → Type} [∀ N, Stored (J N)]

/-- *Search with a target* over the group `V` has a solver of cost `N ^ (s + o(1))`. At the `good` lengths, it lists a
uniform `j` with probability at least `1 / T = N ^ (-x - o(1))`. -/
structure Searches (good : Set ℕ) [∀ N, Fintype (J N)] [∀ N, Numbered (E N)] [∀ N, Finite (E N)]
    (position : ∀ N, J N → C → E N) (V : ℕ → Type) [∀ N, AddCommGroup (V N)] [∀ N, Finite (V N)] [∀ N, Stored (V N)]
    (s x : ℝ) : Prop where
  reads : Count E s
  solver : ∃ (A : ∀ N, (E N → V N) × V N → Law (Set (J N))) (T : ℕ → ℕ), Prints s A ∧ Param T ∧ Grows T x ∧
    ∀ᶠ N in atTop, N ∈ good → 1 ≤ T N * 𝔼 j, listsTarget (position N) (A N) j

/-- An algorithm of cost `N ^ (L + o(1))` lists *all* the zeros of a uniform table with entries in `V`. At the `good`
lengths, it fails with negligible probability. -/
structure ListsZeros (good : Set ℕ) [Numbered C] [∀ N, AddCommGroup (J N)] [∀ N, AddCommGroup (P N)]
    [∀ N, Numbered (P N)] [∀ N, Finite (P N)] (H : ∀ N, Hypergraph (J N) C (P N))
    (V : ℕ → Type) [∀ N, AddCommGroup (V N)] [∀ N, Finite (V N)] [∀ N, Stored (V N)] (L : ℝ) : Prop where
  reads : Count P L
  lister : ∃ (list : ∀ N, Table C (P N) (V N) → Law (Set (J N))) (ε : ℕ → ℝ), Prints L list ∧ Negligible ε ∧
    ∀ᶠ N in atTop, N ∈ good → MissesAtMost (H N) (list N) (ε N)

variable {good : Set ℕ} [∀ N, Fintype (J N)] [∀ N, Numbered (E N)] [∀ N, Finite (E N)] {position : ∀ N, J N → C → E N}
  {V V' : ℕ → Type} [∀ N, AddCommGroup (V N)] [∀ N, Finite (V N)] [∀ N, Stored (V N)] {s t x : ℝ}

theorem Searches.nonneg : Searches good position V s x → 0 ≤ s ∧ 0 ≤ x
  | ⟨_, _, _, cost, _, grows, _⟩ => ⟨cost.nonneg, grows.nonneg⟩

/-- A solver for a group serves for any group that maps onto it. -/
theorem Searches.of_surjective [∀ N, Stored (E N)] [Index E] [∀ N, AddCommGroup (V' N)] [∀ N, Finite (V' N)]
    [∀ N, Stored (V' N)] [Sized V' t] (h : Searches good position V s x) (φ : ∀ N, V' N → V N)
    (add : ∀ N u v, φ N (u + v) = φ N u + φ N v) (onto : ∀ N, Function.Surjective (φ N)) (hφ : Local φ)
    (short : t ≤ 0 := by exponents) : Searches good position V' s x := by
  obtain ⟨reads, A, T, cost, param, grows, succeeds⟩ := h
  have := cost.nonneg
  have image : Fast s fun N (p : (E N → V' N) × V' N) => (fun e => φ N (p.1 e), φ N p.2) :=
    Local.fast (by locality) .infer cost.input
  refine ⟨reads, _, T, cost.comp image, param, grows, succeeds.mono fun N succeeds mem => ?_⟩
  convert succeeds mem using 3 with j
  have uniform := law_pi_unif fun _ : E N => law_of_surjective (.mk' (φ N) (add N)) (onto N)
  rw [listsTarget, listsTarget, ← ex_unif_comp uniform]
  exact Law.ex_congr _ fun h => congrArg (fun σ => (A N (_, σ)).pr _) (map_sum (AddMonoidHom.mk' (φ N) (add N)) ..)

omit [Model] in
/-- The probability of failure that Lemma 6.4 gives, with `log² N` as its parameter. -/
theorem negligible_exp : Negligible fun N => Real.exp (-(repetitions N / 2)) :=
  (Negligible.pow_repetitions (Real.exp_pos (-(1 / 2))) (Real.exp_lt_one_iff.2 (by norm_num))).of_le fun N => by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    linarith

end AverageThreeSum
