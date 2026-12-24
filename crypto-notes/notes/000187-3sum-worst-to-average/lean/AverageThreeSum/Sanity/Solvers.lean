import AverageThreeSum.Graphs.Planted
import AverageThreeSum.Sanity.Solvers.Lists

/-!
# The hypotheses about solvers are not empty

The theorems assume a solver that beats the textbook algorithm. Here we check that the textbook algorithm itself meets
the definitions. In both models, each kind of random problem is solved with constant success: lists at any exponent
above 2, for a group of order near `n³`, and `k`-cliques at any exponent above `k`, for a modulus near `n ^ k`. (For
lists of integers this is part of `Wedge`.)

The results are `residue_lists_solved`, `planted_residues_detected`, `vector_lists_solved`, `random_cliques_solved` and
`unique_cliques_solved`.
-/

noncomputable section
namespace AverageThreeSum
open MerklePuzzles Filter

/-- In both models and at every exponent above `k`, the problem has a solver with constant success. -/
def SolvedAbove (k : ℝ) (R : ℕ → Problem) : Prop := ∃ p > (0 : ℝ), ∀ cost, ∀ ϑ > k, HasSolver cost R ϑ fun _ => p

/-- In both models and at every exponent above `k`, the function is computed without error. -/
def ComputedAbove (k : ℝ) {X Y : ℕ → Type} [∀ n, Written (X n)] [∀ n, Written (Y n)] (f : ∀ n, X n → Y n) : Prop :=
  ∀ cost : Cost, ∀ ϑ > k, cost.AtMost (fun n => withoutCoins (f n)) ϑ

theorem SolvedAbove.of_function {k p : ℝ} {R : ℕ → Problem} {f : ∀ n, (R n).Input → (R n).Output}
    (cheap : ComputedAbove k f) (works : ∀ᶠ n in atTop, p ≤ (R n).success (withoutCoins (f n)))
    (pos : 0 < p := by positivity) : SolvedAbove k R :=
  ⟨p, pos, fun cost ϑ lt => ⟨_, cheap cost ϑ lt, works⟩⟩

/-! ## Searches, for lists and graphs alike -/

/-- The number of triples or cliques is within a factor `C` of the order of the group. -/
structure Comparable (C : ℕ) (J Γ : Type) [Fintype J] : Prop where
  few : Fintype.card J ≤ C * Nat.card Γ
  many : Nat.card Γ ≤ C * Fintype.card J

namespace Comparable
variable {C : ℕ} {J Γ : Type} [Fintype J] [Finite Γ] [Nonempty Γ] (h : Comparable C J Γ)
include h

theorem pos : 0 < C := Nat.pos_of_mul_pos_right (Nat.card_pos.trans_le h.many)

theorem nonempty : Nonempty J := Fintype.card_pos_iff.1 (Nat.pos_of_mul_pos_left (Nat.card_pos.trans_le h.many))

theorem density_mem : density J Γ ∈ Set.Icc (1 / C : ℝ) C := by
  have order : (0 : ℝ) < Nat.card Γ := Nat.cast_pos.2 Nat.card_pos
  rw [Set.mem_Icc, density, div_le_div_iff₀ (Nat.cast_pos.2 h.pos) order, div_le_iff₀ order, one_mul, mul_comm]
  exact_mod_cast And.intro h.many h.few

end Comparable

section
variable {X J Γ : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, Finite (X n)] [∀ n, Written (X n)] [∀ n, Fintype (J n)]
  [∀ n, Written (J n)] [∀ n, AddCommGroup (Γ n)] [∀ n, Finite (Γ n)]

/-- The three searches that occur both for lists and for graphs. -/
def searchProblems (sum : ∀ n, X n → J n → Γ n) : List (ℕ → Problem) :=
  [fun n => search (sum n), fun n => plantedSearch (sum n), fun n => plantedRecovery (sum n)]

theorem searches_solved {sum : ∀ n, X n → J n → Γ n} {f : ∀ n, X n → Option (J n)} {k : ℝ} {C : ℕ}
    (cheap : ComputedAbove k f) (finds : ∀ n, AlwaysFinds (sum n) (f n)) (free : ∀ n, FreeSums (sum n))
    (comparable : ∀ᶠ n in atTop, Comparable C (J n) (Γ n)) : ∀ R ∈ searchProblems sum, SolvedAbove k R := by
  have pos : 0 < C := comparable.exists.elim fun _ => Comparable.pos
  simp only [searchProblems, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, nofun⟩
  · exact .of_function cheap <| comparable.mono fun n comparable =>
      have := comparable.nonempty
      (finds n).le_success_search (free n) comparable.density_mem
  · exact .of_function cheap <| comparable.mono fun n comparable =>
      have := comparable.nonempty
      ((finds n).success_plantedSearch (free n)).ge
  · exact .of_function cheap <| comparable.mono fun n comparable =>
      have := comparable.nonempty
      (finds n).le_success_plantedRecovery (free n) comparable.density_mem.2

/-! ## Lists -/

variable [∀ n, Written (Γ n)]

variable (Γ) in
/-- All the problems on lists that occur in Corollary 5.4. -/
def listProblems : List (ℕ → Problem) :=
  (fun n => plantedDecision (tripleSum (Γ n) n)) :: (fun n => decisionWithTarget (tripleSum (Γ n) n)) ::
    (fun n => searchWithTarget (tripleSum (Γ n) n) 1) :: searchProblems fun n => tripleSum (Γ n) n

variable [∀ n, Stored (Γ n)] [∀ n, Numbered (Γ n)]

variable (Γ) in
/-- The textbook algorithm is run with a target or without, and it returns a triple or only says if there is one. -/
private structure TextbookCosts (cost : Cost) (ϑ : ℝ) : Prop where
  searches : cost.AtMost (fun n => withoutCoins fun h : Fin n → Γ n => textbookSearch (h, 0)) ϑ
  decides : cost.AtMost (fun n => withoutCoins fun h : Fin n → Γ n => (textbookSearch (h, 0)).isSome) ϑ
  searchesTarget : cost.AtMost (fun n => withoutCoins fun (p : (Fin n → Γ n) × Γ n) (_ : Fin 1) => textbookSearch p) ϑ
  decidesTarget : cost.AtMost (fun n => withoutCoins fun p : (Fin n → Γ n) × Γ n => (textbookSearch p).isSome) ϑ

omit [∀ n, Finite (Γ n)] in
private theorem textbookCosts (group : ∀ [Scale] [Model], Arithmetic Γ) (cost : Cost) {ϑ : ℝ} (lt : 2 < ϑ) :
    TextbookCosts Γ cost ϑ := by
  obtain ⟨_, _, _⟩ := cost.exists_model
  obtain ⟨_, legible, _, _⟩ := @group _ _
  have := legible.sized
  have := Grows.length
  have zero {X : ℕ → Type} [∀ n, Stored (X n)] : Local fun n (_ : X n) => (0 : Γ n) :=
    .formula (fun n _ => (0 : ℕ) • number.symm ⟨0, (number (0 : Γ n)).pos⟩) fun _ _ => zero_nsmul _
  have withTarget := fast_textbookSearch group
  have withZero := withTarget.call fun n (h : Fin n → Γ n) => (h, 0)
  exact {
    searches := cost.atMost_of_fast withZero lt
    decides := cost.atMost_of_fast (withZero.step fun _ _ found => found.isSome) lt
    searchesTarget := cost.atMost_of_fast (withTarget.step fun _ _ found (_ : Fin 1) => found) lt
    decidesTarget := cost.atMost_of_fast (withTarget.step fun _ _ found => found.isSome) lt }

private theorem two_pow_log2_le (ρ : ℕ) {n : ℕ} (pos : 0 < n) : 2 ^ (ρ * n.log2) ≤ n ^ ρ :=
  (pow_mul' ..).trans_le (Nat.pow_le_pow_left (Nat.log2_self_le pos.ne') ρ)

/-- Telling a planted list from a uniform one stays possible in larger groups. -/
private theorem plantedDecision_solved (group : ∀ [Scale] [Model], Arithmetic Γ)
    (large : ∀ n, n ^ 3 ≤ 8 * Nat.card (Γ n)) : SolvedAbove 2 fun n => plantedDecision (tripleSum (Γ n) n) := by
  refine .of_function (p := Real.exp (-(2 * (8 : ℕ)))) (fun cost _ lt => (textbookCosts group cost lt).decides) ?_
  filter_upwards [eventually_gt_atTop 16] with n long
  have := nonempty_triple (n := n) (by omega)
  exact (exp_le_pr_no_triple 0 (large n) long).trans
    (textbookSearch_finds.target_zero.success_plantedDecision (freeSums_tripleSum _ n)).ge

private theorem lists_solved (group : ∀ [Scale] [Model], Arithmetic Γ) (order : ∀ n, count (Γ n) = 2 ^ (3 * n.log2)) :
    ∀ R ∈ listProblems Γ, SolvedAbove 2 R := by
  simp only [← natCard_eq_count] at order
  have large (n : ℕ) : n ^ 3 ≤ 8 * Nat.card (Γ n) :=
    (Nat.pow_le_pow_left Nat.lt_log2_self.le 3).trans_eq (by rw [order]; ring)
  have comparable : ∀ᶠ n in atTop, Comparable 27 (Triple n) (Γ n) := (eventually_ge_atTop 3).mono fun n three =>
    ⟨by linarith [card_triple_le n, large n],
      order n ▸ (two_pow_log2_le 3 (by omega)).trans (cube_le_card_triple three)⟩
  have finds (n : ℕ) := textbookSearch_finds (Γ := Γ n) (n := n)
  have free (n : ℕ) := freeSums_tripleSum (Γ n) n
  simp only [listProblems, List.forall_mem_cons]
  refine ⟨plantedDecision_solved group large, ?_, ?_, ?_⟩
  · refine .of_function (p := Real.exp (-(2 * (8 : ℕ))))
      (fun cost _ lt => (textbookCosts group cost lt).decidesTarget) ?_
    filter_upwards [comparable, eventually_gt_atTop 16] with n comparable long
    have := comparable.nonempty
    exact (Law.const_le_ex _ fun σ => exp_le_pr_no_triple σ (large n) long).trans
      ((finds n).success_decisionWithTarget (free n)).ge
  · refine .of_function (p := 1 / (1 + (27 : ℕ))) (fun cost _ lt => (textbookCosts group cost lt).searchesTarget) ?_
    filter_upwards [comparable] with n comparable
    have := comparable.nonempty
    exact (finds n).le_success_searchWithTarget (free n) comparable.density_mem.2
  · exact searches_solved (fun cost _ lt => (textbookCosts group cost lt).searches) (fun n => (finds n).target_zero)
      free comparable

end

/-- The number `ρ ⌊log n⌋` of bits can serve as a parameter. -/
private theorem bitLength_known [Scale] [Model] (ρ : ℕ) :
    (Param fun n => ρ * n.log2) ∧ (Small fun n => ρ * n.log2) ∧ Poly fun n => 2 ^ (ρ * n.log2) := by
  have := Grows.length
  have : Param fun n => Nat.log 2 n := .log fun _ => le_rfl
  have : Small fun n => Nat.log 2 n := .of_le logScale fun n => Nat.le_succ_of_le (Nat.log_mono_right (le_scale n))
  have power : Grows (fun n => n ^ ρ) (ρ * 1) := .infer
  have order := power.of_eventually_le ((eventually_gt_atTop 0).mono fun _ => two_pow_log2_le ρ)
  simp only [Nat.log2_eq_log_two] at order ⊢
  exact ⟨inferInstance, inferInstance, order.poly⟩

/-- **Lists modulo a power of two near `n³`.** -/
theorem residue_lists_solved : ∀ R ∈ listProblems fun n => ZMod (2 ^ (3 * n.log2)), SolvedAbove 2 R :=
  lists_solved (let ⟨_, _, poly⟩ := bitLength_known 3; have := Param.pow poly; .residues _) fun _ => rfl

/-- **The problem of `MainForDistinguishers`,** for every `ρ`. -/
theorem planted_residues_detected {ρ : ℕ} (three : 3 ≤ ρ) :
    SolvedAbove 2 fun n => plantedDecision (tripleSum (ZMod (2 ^ (ρ * n.log2))) n) :=
  plantedDecision_solved (let ⟨_, _, poly⟩ := bitLength_known ρ; have := Param.pow poly; .residues _) fun n =>
    calc n ^ 3 ≤ 8 * 2 ^ (3 * n.log2) := (Nat.pow_le_pow_left Nat.lt_log2_self.le 3).trans_eq (by ring)
      _ ≤ 8 * 2 ^ (ρ * n.log2) := by gcongr
      _ = _ := by rw [Nat.card_zmod]

/-- **Lists of vectors with `3 ⌊log n⌋` bits.** This includes the problem of `MainForXor`. -/
theorem vector_lists_solved : ∀ R ∈ listProblems fun n => Fin (3 * n.log2) → ZMod 2, SolvedAbove 2 R :=
  lists_solved (let ⟨_, _, poly⟩ := bitLength_known 3; .bits _ poly) fun _ => rfl

/-! ## Graphs -/

theorem exhaustiveSearch_finds {X J Γ : Type} [AddCommGroup Γ] [Numbered J] (sum : X → J → Γ) :
    AlwaysFinds sum fun h => someWith fun j => sum h j = 0 where
  sound h j found := by
    obtain ⟨i, earliest, rfl⟩ := Option.map_eq_some_iff.1 found
    exact (first_eq_some.1 earliest).1
  complete h j zero :=
    Option.isSome_iff_exists.2 ((someWith_spec (p := fun j => sum h j = 0) ⟨j, zero⟩).imp fun _ => And.left)

variable {k : ℕ} {R : ℕ → Problem}

/-- Exhaustive search solves the four problems on cliques, for any modulus near `n ^ k`. -/
private theorem IsCliqueProblem.solvedAbove {P : ℕ → ℕ} [∀ n, NeZero (P n)] (problem : IsCliqueProblem k P R)
    (two : 2 ≤ k) (known : ∀ [Scale] [Model], Param P) (range : ∀ n, 0 < n ^ k → n ^ k ≤ P n ∧ P n ≤ 3 * n ^ k) :
    SolvedAbove k R := by
  have : Fact (2 ≤ k) := ⟨two⟩
  have cheap : ComputedAbove k fun n w => someWith fun j => cliqueWeight (ZMod (P n)) k n w j = 0 := fun cost ϑ lt => by
    obtain ⟨_, _, _⟩ := cost.exists_model
    have := @known _ _
    have := Grows.length
    have : (2 : ℝ) ≤ k := by exact_mod_cast two
    exact cost.atMost_of_fast ((fast_someWith (a := k) fun n => Fin k → Fin n).call
      (fun n w j => cliqueWeight (ZMod (P n)) k n w j = 0) (by unfold cliqueWeight; locality)) lt
  have cliques (n : ℕ) : Fintype.card (Fin k → Fin n) = n ^ k := card_eq_count _
  have order (n : ℕ) : Nat.card (ZMod (P n)) = P n := natCard_eq_count _
  have comparable : ∀ᶠ n in atTop, Comparable 3 (Fin k → Fin n) (ZMod (P n)) := by
    filter_upwards [eventually_gt_atTop 0] with n pos
    have := range n (Nat.pow_pos pos)
    constructor <;> rw [cliques, order] <;> omega
  have searches := searches_solved cheap (fun _ => exhaustiveSearch_finds _) (fun _ => freeSums_cliqueWeight) comparable
  cases problem with
  | uniqueSearch sparse =>
    refine .of_function (p := 1) cheap ?_
    filter_upwards [comparable, sparse] with n comparable sparse
    have := comparable.nonempty
    have := NeZero.pos (P n)
    exact ((exhaustiveSearch_finds _).success_uniqueSearch freeSums_cliqueWeight (by rw [cliques, order]; omega)).ge
  | _ => exact searches _ (by simp [searchProblems])

/-- **Cliques modulo `n ^ k`.** For `k = 3` this includes the problem of `ShortestPaths`. -/
theorem random_cliques_solved (two : 2 ≤ k) (problem : IsCliqueProblem k (fun n => max (n ^ k) 1) R) :
    SolvedAbove k R :=
  problem.solvedAbove two (.of_eq (fun n => n ^ k - 1 + 1) fun _ => by omega) fun _ _ => by omega

/-- **The only clique of weight zero.** For this problem the statements ask for a modulus of at least `2 n ^ k`. -/
theorem unique_cliques_solved (two : 2 ≤ k) :
    SolvedAbove k fun n => uniqueSearch (cliqueWeight (ZMod (2 * n ^ k + 1)) k n) :=
  (IsCliqueProblem.uniqueSearch (P := fun n => 2 * n ^ k + 1) (.of_forall fun _ => Nat.le_succ _)).solvedAbove two
    inferInstance fun _ _ => by omega

end AverageThreeSum
