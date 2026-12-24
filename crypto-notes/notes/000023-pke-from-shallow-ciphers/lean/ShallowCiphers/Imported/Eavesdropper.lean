import ShallowCiphers.Oracle.Protocols
import Shared.Cryptography.Ideal.Adaptive
import Walking.Minicrypt.RandomOracle

/-! # The eavesdropper of Barak and Mahmoody

Fact 12.7: if the parties make few queries to a random oracle, then an eavesdropper who makes polynomially many does
almost as well as they do. The theorem is proved in the project `walking-out-of-minicrypt`, and this file translates it. It needs only that
the answers of the oracle are independent, so some of them may be fixed. -/

noncomputable section
namespace ShallowCiphers
open Cryptography Finset
open QueryModel (Enum QueryTree Randomness lsum lprod total)

variable {Q R A B M K α : Type} {n q : ℕ}

/-! ## Algorithms and protocols -/

private theorem exists_tree {f : (Q → R) → α} (h : HasQueries f q) :
    ∃ t : QueryTree Q R α, (∀ ω, t.run ω = f ω) ∧ ∀ ω, (t.log ω).length ≤ q := by
  have same (C : QueryAlg Q R α) : ∃ t : QueryTree Q R α, ∀ ω, t.run ω = C.run ω ∧ t.log ω = C.trace ω := by
    induction C with
    | ret a => exact ⟨.ret a, fun _ => ⟨rfl, rfl⟩⟩
    | ask x _ ih =>
      choose t same using ih
      exact ⟨.ask x t, fun ω => by simp [QueryTree.run, QueryTree.log, same]⟩
  obtain ⟨C, few, computes⟩ := h
  obtain ⟨t, same⟩ := same C
  exact ⟨t, fun ω => (same ω).1.trans (computes ω), fun ω => (same ω).2 ▸ few.length_trace_le ω⟩

private theorem hasQueries_run [Nonempty α] {t : QueryTree Q R α} (few : ∀ ω, (t.log ω).length ≤ q) :
    HasQueries (t.run ·) q := by
  have same (t : QueryTree Q R α) : ∃ C : QueryAlg Q R α, ∀ ω, t.run ω = C.run ω ∧ t.log ω = C.trace ω := by
    induction t with
    | ret a => exact ⟨.ret a, fun _ => ⟨rfl, rfl⟩⟩
    | ask x _ ih =>
      choose C same using ih
      exact ⟨.ask x C, fun ω => by simp [QueryTree.run, QueryTree.log, same]⟩
  obtain ⟨C, same⟩ := same t
  simp only [same, QueryAlg.length_trace] at few ⊢
  exact .of_length_le few

/-- In `walking-out-of-minicrypt`, Eve finds the key of the party who speaks second. So the two exchange their names, and an empty message
comes first. -/
private theorem exists_trees [Nonempty M] {P : (Q → R) → Protocol A B M K} (few : MakesFewQueries P n q) :
    ∃ (empty : M) (W : QueryModel.Protocol Q R M K B A), ∀ b a ω,
      W.transcript b a ω = empty :: (P ω).transcript a b ∧
      W.keyA b a ω = (P ω).keyB b ((P ω).transcript a b) ∧ W.keyB b a ω = (P ω).keyA a ((P ω).transcript a b) ∧
      W.costA b a ω ≤ n * q + q ∧ W.costB b a ω ≤ n * q + q := by
  obtain ⟨empty⟩ := ‹Nonempty M›
  choose sayA runSayA costSayA using fun a seen => exists_tree (few.sayA a seen)
  choose sayB runSayB costSayB using fun b seen => exists_tree (few.sayB b seen)
  choose keyA runKeyA costKeyA using fun a seen => exists_tree (few.keyA a seen)
  choose keyB runKeyB costKeyB using fun b seen => exists_tree (few.keyB b seen)
  let W : QueryModel.Protocol Q R M K B A := {
    rounds := n + 1
    alice := ⟨fun b sent _ => if sent.isEmpty then .ret empty else sayB b sent.tail, fun b sent _ => keyB b sent.tail⟩
    bob := ⟨fun a sent _ => sayA a sent.tail, fun a sent _ => keyA a sent.tail⟩ }
  refine ⟨empty, W, fun b a ω => ?_⟩
  have state (i : ℕ) : (W.state b a ω (i + 1)).msgs = empty :: (P ω).history a b i ∧
      (W.state b a ω (i + 1)).logA.length ≤ i * q ∧ (W.state b a ω (i + 1)).logB.length ≤ i * q := by
    induction i with
    | zero => exact ⟨rfl, Nat.zero_le _, Nat.zero_le _⟩
    | succ i ih =>
      have alice := costSayA a ((P ω).history a b i) ω
      have bob := costSayB b ((P ω).history a b i) ω
      rw [QueryModel.Protocol.state, Protocol.history, Protocol.next, Protocol.length_history', Nat.succ_mul]
      generalize W.state b a ω (i + 1) = before at ih
      by_cases even : i % 2 = 0
      · simp [W, ih.1, runSayA, even, show (i + 1) % 2 = 1 by omega]
        omega
      · simp [W, ih.1, runSayB, even, show (i + 1) % 2 = 0 by omega]
        omega
  obtain ⟨sent, costA, costB⟩ := state n
  replace sent : (W.final b a ω).msgs = empty :: (P ω).transcript a b := by rwa [Protocol.transcript, few.messages]
  exact ⟨sent, (runKeyB ..).trans (by rw [sent]; rfl), (runKeyA ..).trans (by rw [sent]; rfl),
    List.length_append.trans_le (Nat.add_le_add costA (costKeyB ..)),
    List.length_append.trans_le (Nat.add_le_add costB (costKeyA ..))⟩

/-! ## Probabilities -/

local instance enumOfFintype [Fintype α] : Enum α := ⟨univ.toList, nodup_toList _, fun _ => mem_toList.2 (mem_univ _)⟩

private theorem total_eq [Fintype α] (φ : α → ℚ) : total φ = ∑ a, φ a := by
  have sum (l : List α) : lsum l φ = (l.map φ).sum := by induction l <;> simp [lsum, *]
  exact (sum _).trans (sum_map_toList ..)

private theorem lprod_eq [Fintype α] (φ : α → ℚ) : lprod Enum.elems φ = ∏ a, φ a := by
  have prod (l : List α) : lprod l φ = (l.map φ).prod := by induction l <;> simp [lprod, *]
  exact (prod _).trans (prod_map_toList ..)

variable [Fintype Q] [DecidableEq Q] [Fintype R] [Nonempty R] [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
  {τ : List (Q × R)}

/-- Given τ, each answer is uniform among those that τ allows. -/
private theorem exists_randomness (possible : Possible (randomOracle Q R) τ) : ∃ D : Randomness Q R B A, ∀ E,
    (D.Pr E : ℝ) = (given (randomOracle Q R) τ).ex fun ω => (unif (A × B)).pr fun s => E s.2 s.1 ω := by
  classical
  obtain ⟨allowed, box⟩ : ∃ allowed : Q → Finset R, univ.filter (Agrees · τ) = Fintype.piFinset allowed :=
    ⟨fun x => univ.filter fun y => ∀ y', (x, y') ∈ τ → y = y', by ext; simp [Agrees]⟩
  have some : (univ.filter (Agrees · τ)).Nonempty := possible.imp fun ω h => by simpa using h.2
  have mass (ω : Q → R) :
      (given (randomOracle Q R) τ).mass ω = ∏ x, if ω x ∈ allowed x then (#(allowed x) : ℝ)⁻¹ else 0 := by
    rw [given, unif_cond _ some, mass_unifOn, box, prod_ite_zero]
    simp
  rw [box, Fintype.piFinset_nonempty] at some
  refine ⟨⟨fun _ => 1 / Fintype.card B, fun _ => 1 / Fintype.card A,
    fun x y => if y ∈ allowed x then (#(allowed x) : ℚ)⁻¹ else 0, fun _ => by positivity, fun _ => by positivity,
    fun _ _ => by positivity, by simp [total_eq], by simp [total_eq], fun x => by simp [total_eq, (some x).ne_empty]⟩,
    fun E => ?_⟩
  simp only [Law.pr_eq]
  rw [Law.ex_comm, ex_unif_pair, Law.ex_comm]
  simp only [Randomness.Pr, QueryModel.ind, total_eq, lprod_eq, Law.ex_eq_sum_mass, mass, mass_unif, mul_sum, mul_assoc]
  push_cast [apply_ite (Rat.cast : ℚ → ℝ)]
  rfl

/-- **Barak and Mahmoody.** With O(n²q²k) queries, an eavesdropper leaves the protocol an advantage of at most 1/k, on
average over the oracles with the answers τ. -/
theorem barak_mahmoody [Nonempty M] [Nonempty K] {P : (Q → R) → Protocol A B M K} (few : MakesFewQueries P n q)
    (pos : 0 < q) {k : ℕ} (k_pos : 0 < k) (possible : Possible (randomOracle Q R) τ) :
    ∃ eve : (Q → R) → List M → K, (∀ seen, HasQueries (eve · seen) (42 * (n * q + q) ^ 2 * k)) ∧
      (given (randomOracle Q R) τ).ex (fun ω => advantageOver (P ω) (eve ω)) ≤ 1 / k := by
  obtain ⟨empty, W, same⟩ := exists_trees few
  obtain ⟨D, probability⟩ := exists_randomness (A := A) (B := B) possible
  have k_pos' : (0 : ℚ) < k := Nat.cast_pos.2 k_pos
  obtain ⟨N, bound, -, eve, asks, wins⟩ := Walking.random_oracle_upper_bound Q R M K B A D W (n * q + q) (n * q + q) (1 / k)
    (by omega) (by omega) (one_div_pos.2 k_pos') ((div_le_one k_pos').2 (Nat.one_le_cast.2 k_pos))
    (fun b a ω => (same b a ω).2.2.2.1) fun b a ω => (same b a ω).2.2.2.2
  have queries : N ≤ 42 * (n * q + q) ^ 2 * k := by
    rw [mul_one_div, div_le_iff₀ k_pos', mul_assoc 42, ← pow_two] at bound
    exact_mod_cast bound
  refine ⟨fun ω seen => (eve (empty :: seen)).run ω, fun seen => hasQueries_run fun ω => (asks _ ω).trans queries, ?_⟩
  replace wins := (Rat.cast_le (K := ℝ)).2 wins
  push_cast at wins
  simp only [probability, same] at wins
  simp only [advantageOver, Law.ex_sub]
  exact sub_le_comm.1 wins

end ShallowCiphers
