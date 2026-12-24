import SmallMemory.Main
import SmallMemory.Parties.DepthFirst
import SmallMemory.Attacks.Sorting
import SmallMemory.Attacks.Grover

/-!
# Checks on the definitions

The strongest check is Section 5: in the very model of Theorem 4.3, an eavesdropper with more memory or more queries finds the key.
We put the theorem and the attacks side by side, join the costs to the security in the rows of Table 1, and add a few smaller
checks. An eavesdropper can do no more than an ordinary quantum query algorithm (`Eavesdropper.exists_queryAlgorithm`, in
`Seed/Queries`), and every such algorithm is an eavesdropper of its own size (`Eavesdropper.exists_of_queryAlgorithms`).
-/

noncomputable section
namespace SmallMemory
open Filter Complexity Shared.Quantum

/-- Memory is what makes the difference. One and the same efficient protocol withstands `N ^ 100` queries with `N ^ 0.99` qubits,
and falls to `N n⁴` queries with `N n³` qubits. -/
theorem memory_matters : ∃ P : ∀ n, StreamingProtocol (Input n) (Output n), StreamingProtocol.IsEfficient P ∧ ∀ᶠ n : ℕ in atTop,
    Secure (P n).run (queries := N n ^ (100 : ℝ)) (memory := N n ^ (0.99 : ℝ)) (N n ^ (-n / 6 : ℝ)) ∧
      ¬ Secure (P n).run (queries := N n * n ^ 4) (memory := N n * n ^ 3) (1 - 1 / N n ^ n) := by
  obtain ⟨P, carriesOut, efficient, -, -, -, secure⟩ := keyAgreementFromAHash
  refine ⟨P, efficient, ?_⟩
  filter_upwards [secure 100 0.01 (by norm_num) (by norm_num), sorting] with n withstands ⟨_, _, falls⟩
  exact ⟨withstands.mono le_rfl (N_rpow_le n (by norm_num)), mt ((sameSecurity n _ (P n) (carriesOut n)).2 ..).1 falls⟩

/-- Eve's register is always in a valid state. -/
theorem Eavesdropper.isDensity_state {X Y View Out : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
    (E : Eavesdropper X Y View Out) (H : X → Y) (view : View) (c : E.Coins) (q : ℕ) : IsDensity (E.state H view c q) := by
  induction q with
  | zero => exact (E.isChannel view c 0).isDensity (isState_ket _).isDensity
  | succ q ih =>
    exact (E.isChannel view c _).isDensity (((isUnitary_standardOracle H).kronecker isUnitary_one).isChannel.isDensity ih)

section Model
open Matrix Finset
open scoped Kronecker
variable {X Y T View Out : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

/-- Eve's output may depend on her view: her last channel measures the register and tests the result. -/
theorem Eavesdropper.exists_testing [Nontrivial Y] (E : Eavesdropper X Y View Out) (test : View → (X × Y) × E.Work → Prop) :
    ∃ D : Eavesdropper X Y View Bool, D.queries = E.queries ∧ D.memory = E.memory ∧
      ∀ H view, D.prob H view true = E.coins.ex fun c => expectation (proj (test view)) (E.state H view c E.queries) := by
  classical
  obtain ⟨yes, no, ne⟩ := exists_pair_ne Y
  let mark (view r) : (X × Y) × E.Work := ((E.start.1.1, if test view r then yes else no), E.start.2)
  let Φ (view) (ρ : Op ((X × Y) × E.Work)) := ∑ r, ketbra (ket (mark view r)) (ket r) * ρ * (ketbra (ket (mark view r)) (ket r))ᴴ
  have channel (view) : IsChannel (Φ view) := isChannel_kraus <| by
    ext i j
    simp [Matrix.sum_apply, Matrix.mul_apply, ketbra_apply, ket_apply, Matrix.one_apply, eq_comm]
  have marks (view ρ) : expectation (proj fun r => decide (r.1.2 = yes) = true) (Φ view ρ) = expectation (proj (test view)) ρ := by
    have entry (i) : (Φ view ρ i i).re = ∑ r, if i = mark view r then (ρ r r).re else 0 := by
      simp +contextual [Φ, Matrix.sum_apply, Matrix.mul_apply, ketbra_apply, ket_apply, apply_ite Complex.re]
    have tested (r) : (mark view r).1.2 = yes ↔ test view r := by by_cases h : test view r <;> simp [mark, h, ne.symm]
    simp only [expectation_proj, entry, decide_eq_true_eq, ite_sum_zero, ← tested]
    rw [sum_comm]
    exact sum_congr rfl fun r _ => (sum_eq_single (mark view r) (fun i _ hi => by rw [ite_eq_right hi, ite_self]) (by simp)).trans (by simp)
  let D : Eavesdropper X Y View Bool :=
    { E with
      channel := fun view c q ρ => if q = E.queries then Φ view (E.channel view c q ρ) else E.channel view c q ρ
      isChannel := fun view c q => by
        split_ifs
        exacts [(channel view).comp (E.isChannel view c q), E.isChannel view c q]
      output := fun r => decide (r.1.2 = yes) }
  have state (H view c q) (hq : q ≤ E.queries) :
      D.state H view c q = if q = E.queries then Φ view (E.state H view c q) else E.state H view c q := by
    induction q with
    | zero => rfl
    | succ q ih => rw [Eavesdropper.state, ih (by omega), ite_eq_right (by omega)]; rfl
  refine ⟨D, rfl, rfl, fun H view => congrArg E.coins.ex (funext fun c => ?_)⟩
  exact (congrArg _ ((state H view c _ le_rfl).trans (ite_eq_left rfl))).trans (marks view _)

/-- An eavesdropper who finds the key tells it from a uniform string, at the same cost. -/
theorem Eavesdropper.exists_distinguisher [Nontrivial Y] (E : Eavesdropper X Y T Y) {P : KeyAgreement X Y T} {p : ℝ}
    (finds : ∀ H, ∀ o ∈ (P H).support, p ≤ E.prob H o.transcript o.aliceKey) :
    ∃ D : Eavesdropper X Y (T × Y) Bool, D.queries = E.queries ∧ D.memory = E.memory ∧
      p - 1 / Fintype.card Y ≤ D.advantage P := by
  classical
  obtain ⟨D, queries, memory, prob⟩ := (E.reading (Prod.fst : T × Y → T)).exists_testing fun view r => E.output r = view.2
  have accepts (H τ u) : D.prob H (τ, u) true = E.prob H τ u := (prob H _).trans (E.prob_reading Prod.fst H (τ, u) u)
  have random (H τ) : ((unif Y).ex fun u => E.prob H τ u) = 1 / Fintype.card Y := by
    have total (c) : ∑ r, (E.state H τ c E.queries r r).re = 1 := by
      simpa only [trace, Matrix.diag, Complex.re_sum, Complex.one_re] using congrArg Complex.re (E.isDensity_state H τ c E.queries).trace_eq_one
    simp only [ex_unif, Eavesdropper.prob, ← Law.ex_sum, expectation_proj, sum_comm (γ := Y), sum_ite_eq, mem_univ, ite_true, total,
      Law.ex_const]
  refine ⟨D, queries, memory, le_trans ?_ (le_abs_self _)⟩
  simp only [accepts, random, Law.ex_const]
  exact sub_le_sub_right (Law.const_le_ex _ fun H => Law.const_le_ex_support _ (finds H)) _

/-- Ordinary quantum query algorithms, one for each view, make an eavesdropper. Her memory is their query register and workspace. -/
theorem Eavesdropper.exists_of_queryAlgorithms [Nonempty X] [Nontrivial Y] {W : Type} [Fintype W] [Nonempty W] {q : ℕ}
    (A : View → QueryAlgorithm (X × Y) Bool) (work : ∀ view, W ≃ (A view).Work) (queries : ∀ view, (A view).queries = q) :
    ∃ E : Eavesdropper X Y View Bool, E.queries = q ∧ E.memory = Real.logb 2 (Fintype.card ((X × Y) × W)) ∧
      ∀ H view, E.prob H view true = (A view).acceptance (standardOracle H) := by
  classical
  let e (view) : (X × Y) × W ≃ (X × Y) × (A view).Work := (Equiv.refl _).prodCongr (work view)
  let act (view) : ℕ → Op ((X × Y) × W) → Op ((X × Y) × (A view).Work)
    | 0, ρ => traceLeft (ρ ⊗ₖ ketbra (A view).start (A view).start)
    | t + 1, ρ => (A view).step t * ρ.submatrix (e view).symm (e view).symm * ((A view).step t)ᴴ
  have channel (view) : ∀ t, IsChannel (act view t)
    | 0 => isChannel_traceLeft.comp (A view).start_isState.isDensity.isChannel_kronecker
    | t + 1 => ((A view).step_isUnitary t).isChannel.comp (isChannel_submatrix _)
  let E : Eavesdropper X Y View Unit :=
    { Work := W, Coins := Unit, coins := .pure (), queries := q, start := Classical.arbitrary _, output := fun _ => ()
      channel := fun view _ t ρ => (act view t ρ).submatrix (e view) (e view)
      isChannel := fun view _ t => (isChannel_submatrix _).comp (channel view t) }
  have state (H view t) : E.state H view () t =
      (ketbra ((A view).state (standardOracle H) t) ((A view).state (standardOracle H) t)).submatrix (e view) (e view) := by
    induction t with
    | zero =>
      refine congrArg (Matrix.submatrix · _ _) ?_
      ext i j
      simp [act, traceLeft, QueryAlgorithm.state, evolve, ketbra_apply, ket_apply]
    | succ t ih =>
      have query : standardOracle H ⊗ₖ (1 : Op W) = (standardOracle H ⊗ₖ (1 : Op (A view).Work)).submatrix (e view) (e view) := by
        ext i j
        simp [e, Matrix.one_apply]
      rw [Eavesdropper.state, ih, query, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, conj_ketbra]
      refine congrArg (Matrix.submatrix · _ _) ?_
      simp [act, conj_ketbra, QueryAlgorithm.state, evolve_succ_mulVec, ← mulVec_mulVec]
  obtain ⟨D, sameQueries, memory, prob⟩ := E.exists_testing fun view r => (A view).output (e view r) = true
  refine ⟨D, sameQueries, memory, fun H view => (prob H view).trans ?_⟩
  change expectation _ (E.state H view () q) = _
  rw [state, ← queries view]
  exact (expectation_proj_ketbra _ (_ ∘ e view)).trans (outcomeProb_comp_equiv _ (fun z => (A view).output z = true) (e view))

end Model

/-- The hypotheses of Theorem 4.3 can be met. With `N = 2 ^ 1400` and 49 levels, it says this. -/
theorem secure_example {n : ℕ} (hn : n = 1400) :
    Secure (construction n 49) (queries := N n ^ (2.14 : ℝ)) (memory := N n ^ (0.3 : ℝ)) (N n ^ (-n / 6 : ℝ)) := by
  have cast : (n : ℝ) = 1400 := by exact_mod_cast hn
  exact (costsMultiply 0.7 n 49 0 (by norm_num) le_rfl (by norm_num) (by rw [cast]; numerical) (by norm_num)
    (by rw [cast]; norm_num)).mono (N_rpow_le n (by norm_num)) (N_rpow_le n (by norm_num))

/-- With as little memory as the parties have, enough queries find the key. -/
theorem falls_to_rereading {n : ℕ} (hn : 40 ≤ n) (h : ℕ) :
    ¬ Secure (construction n h) (queries := 2 * n * N n * (4 * N n) ^ h) (memory := 30 * (h * n ^ 2 + n ^ 3)) (1 / 2) := fun secure => by
  obtain ⟨E, queries, memory, wins⟩ := Attacks.exists_distinguisher (h := h) hn n.two_pow_pos le_rfl
  have guess : 1 / (Fintype.card (Output n) : ℝ) ≤ 1 / 4 := by
    refine one_div_le_one_div_of_le (by norm_num) ?_
    rw [show Fintype.card (Output n) = 2 ^ (n + 1) * 2 ^ n ^ 2 by simp, ← pow_add]
    exact_mod_cast Nat.pow_le_pow_right two_pos (show 2 ≤ n + 1 + n ^ 2 by omega)
  have cancel : (h * n ^ 2 * N n / (2 ^ n : ℕ) : ℝ) = h * n ^ 2 := by rw [N]; push_cast; field_simp
  linarith [secure E (by rw [N]; exact_mod_cast queries) (cancel ▸ memory)]

/-- With `polylog N` qubits, the factor for each level is about `√N`. At height 0 and for large `N`, she makes
far fewer queries than a table has rows. -/
theorem falls_to_grover {n h : ℕ} (hn : 40 ≤ n) (hh : 20 * h ≤ n) :
    ¬ Secure (construction n h) (queries := n * (1650 * n ^ 2 * √(N n)) ^ (h + 1)) (memory := n ^ 7) (1 / 2) := fun secure => by
  obtain ⟨E, queries, memory, finds⟩ := batchedGrover n h (2 ^ n) hn hh n.two_pow_pos le_rfl
  obtain ⟨D, sameQueries, sameMemory, wins⟩ := E.exists_distinguisher finds
  have cancel (x : ℝ) : x * N n / (2 ^ n : ℕ) = x := by rw [N]; push_cast; field_simp
  have guess : 1 / (Fintype.card (Output n) : ℝ) ≤ 1 / 8 := by
    refine one_div_le_one_div_of_le (by norm_num) ?_
    rw [show Fintype.card (Output n) = 2 ^ (n + 1) * 2 ^ n ^ 2 by simp, ← pow_add]
    exact_mod_cast Nat.pow_le_pow_right two_pos (show 3 ≤ n + 1 + n ^ 2 by omega)
  have error : (2 : ℝ) ^ (-n ^ 2 / 10 : ℝ) ≤ 1 / 4 := by
    have : (40 : ℝ) ≤ n := by exact_mod_cast hn
    exact (two_rpow_le (y := -2) (by nlinarith)).trans (by norm_num)
  rw [cancel] at queries memory
  linarith [secure D (sameQueries ▸ queries.trans_eq (by rw [N]; push_cast; rfl)) (sameMemory ▸ memory)]

/-- The other side of `secure_example`. Within its bounds on queries and memory, Eve breaks a tree of height 1. And within its bound on
memory, she breaks the tree of height 49 with `N ^ 51` queries. -/
theorem insecure_examples {n : ℕ} (hn : n = 1400) :
    ¬ Secure (construction n 1) (queries := N n ^ (2.14 : ℝ)) (memory := N n ^ (0.3 : ℝ)) (1 / 2) ∧
    ¬ Secure (construction n 49) (queries := N n ^ (51 : ℝ)) (memory := N n ^ (0.3 : ℝ)) (1 / 2) := by
  have cast : (n : ℝ) = 1400 := by exact_mod_cast hn
  have le {h : ℕ} {x : ℝ} (hx : 12 + 1400 + 1402 * h ≤ 1400 * x) : 2 * n * N n * (4 * N n) ^ h ≤ N n ^ x := by
    have twelve : LogLE (2 * n) 12 := ⟨by positivity, by rw [cast]; norm_num⟩
    rw [N_rpow, N]
    exact (((twelve.mul (.two_pow n)).mul ((LogLE.four.mul (.two_pow n)).pow h)).mono (by rw [cast]; linarith)).le
  have small {h : ℕ} (hh : h ≤ 49) : (30 * (h * n ^ 2 + n ^ 3) : ℝ) ≤ N n ^ (0.3 : ℝ) := by
    have : (h : ℝ) ≤ 49 := by exact_mod_cast hh
    rw [N_rpow]
    refine le_trans (b := 2 ^ (37 : ℝ)) ?_ (two_rpow_le (by rw [cast]; norm_num))
    rw [cast]
    norm_num
    linarith
  exact ⟨fun secure => falls_to_rereading (by omega) 1 (secure.mono (le (by norm_num)) (small (by norm_num))),
    fun secure => falls_to_rereading (by omega) 49 (secure.mono (le (by norm_num)) (small le_rfl))⟩

/-- The first row of Table 1: efficient parties at a constant height. (The second row is Theorem 1.1.) -/
theorem constant_height {c ε : ℝ} {h₀ : ℕ} (c1 : 1 ≤ c) (ε0 : 0 < ε) (ε1 : ε ≤ 0.7) (enough : 0.7 ≤ 1.2 ^ h₀ * ε) :
    ∃ (P : ∀ n, StreamingProtocol (Input n) (Output n)) (k : ℕ), StreamingProtocol.IsEfficient P ∧
      (∀ n, AlwaysAgrees (P n).run ∧ (P n).CarriesOut (construction n (h₀ + ⌈16 * c / ε⌉₊)) ∧
        (P n).steps ≤ 2 ^ n * (n ^ k + k) ∧ (P n).messages ≤ 2 * (h₀ + ⌈16 * c / ε⌉₊) + 2) ∧
      ∀ᶠ n : ℕ in atTop, Secure (P n).run (queries := N n ^ c) (memory := N n ^ (1 - ε)) (N n ^ (-n / 6 : ℝ)) := by
  generalize hh : h₀ + ⌈16 * c / ε⌉₊ = h
  obtain ⟨P, k, efficient, costs⟩ := levelOrder (fun _ => h) (by polytime) (by fun_prop)
  have same (n) := sameSecurity n _ (P n) (costs n).1
  have large : ∀ᶠ n : ℕ in atTop, 20 * h ≤ ε * n ∧ 350 + 14 * Real.logb 2 n ≤ ε * n := by growth
  exact ⟨P, k, efficient, fun n => ⟨(same n).1, costs n⟩, large.mono fun n large =>
    ((same n).2 ..).2 ((threeHeights c ε h₀ c1 ε0 ε1 enough).1 n h hh.symm (max_le large.1 large.2))⟩

/-- The third row of Table 1, for a rational `ε = a / b`: efficient parties at the largest height that Theorem 4.3 allows. -/
theorem largest_height {a b h₀ : ℕ} {ε : ℝ} (hε : ε = a / b) (ε0 : 0 < ε) (ε1 : ε ≤ 0.7) (enough : 0.7 ≤ 1.2 ^ h₀ * ε) :
    ∃ (P : ∀ n, StreamingProtocol (Input n) (Output n)) (k : ℕ), StreamingProtocol.IsEfficient P ∧
      (∀ n, AlwaysAgrees (P n).run ∧ (P n).CarriesOut (construction n ⌊ε * n / 20⌋₊) ∧
        (P n).steps ≤ 4 ^ ⌊ε * n / 20⌋₊ * 2 ^ n * (n ^ k + k) ∧ (P n).messages ≤ k * (n * 4 ^ ⌊ε * n / 20⌋₊ + 1)) ∧
      ∀ᶠ n : ℕ in atTop, Secure (P n).run (queries := N n ^ (ε ^ 2 * n / 320 - ε * (h₀ + 1) / 16)) (memory := N n ^ (1 - ε))
        (N n ^ (-n / 6 : ℝ)) := by
  have height (n : ℕ) : ⌊ε * n / 20⌋₊ = a * n / (b * 20) := by
    rw [← Nat.floor_div_eq_div (K := ℝ), hε]
    push_cast
    congr 1
    ring
  obtain ⟨P, k, efficient, costs⟩ := depthFirstOrder (fun n => ⌊ε * n / 20⌋₊) (by simp only [height]; polytime)
  have same (n) := sameSecurity n _ (P n) (costs n).1
  exact ⟨P, k, efficient, fun n => ⟨(same n).1, costs n⟩,
    (threeHeights 1 ε h₀ le_rfl ε0 ε1 enough).2.2.mono fun n => ((same n).2 ..).2⟩

/-- The parties' memory is all that they have: without room for a key, they cannot carry out the construction. -/
theorem StreamingProtocol.CarriesOut.le_memory {n h : ℕ} {P : StreamingProtocol (Input n) (Output n)}
    (carriesOut : P.CarriesOut (construction n h)) : n + 1 + n ^ 2 ≤ P.memory := by
  obtain ⟨write, -, run⟩ := carriesOut
  have onto : Function.Surjective P.alice.key := fun y => by
    obtain ⟨o, possible, key⟩ : ∃ o ∈ (P.run fun _ => y).support, o.aliceKey = y :=
      run _ ▸ ⟨_, Law.mem_support_map.2 ⟨_, mem_support_construction.2 ⟨0, 0, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨⟨a, b, said⟩, -, rfl⟩ := Law.mem_support_map.1 possible
    exact ⟨a, key⟩
  have := Fintype.card_le_of_surjective _ onto
  rw [show Fintype.card (Output n) = 2 ^ (n + 1) * 2 ^ n ^ 2 by simp, ← pow_add] at this
  exact (Nat.pow_le_pow_iff_right one_lt_two).1 (by simpa using this)

/-- The query and its answer take up only `O(n³)` of Eve's `N ^ (1 - ε)` qubits. -/
theorem card_query (n : ℕ) : Fintype.card (Input n × Output n) = 2 ^ (n ^ 3 + 9 * n ^ 2 + n + 1) := by
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  ring

end SmallMemory
