import Shared.Cryptography.Ideal.Permutations

/-!
# Distinguishers with forward queries only

Such a distinguisher may be assumed to ask exactly `q` distinct queries. Its transcript is then just the list of the `q` answers,
which is uniform if the oracle is a random function. This gives a convenient form of the expectation method (Lemma 5.1).
-/

noncomputable section
namespace LubyRackoffSix
open Cryptography Finset Function

variable {Q R α : Type} {q : ℕ}

/-! ## The fraction by which a probability falls short -/

/-- The amount by which a ratio of probabilities falls short of 1. -/
def shortfall (t : ℝ) : ℝ := (1 - t)⁺

/-- Revealing more can only help a distinguisher. -/
theorem shortfall_ex_le (μ : Law α) (φ : α → ℝ) : shortfall (μ.ex φ) ≤ μ.ex fun a => shortfall (φ a) := by
  refine max_le ?_ (μ.ex_nonneg _ fun _ => posPart_nonneg _)
  simpa only [Law.ex_sub, Law.ex_const] using μ.ex_mono (ψ := fun a => shortfall (φ a)) fun a => le_posPart (1 - φ a)

/-- The distance from the uniform law is at most the mean shortfall. -/
theorem close_unif_shortfall [Fintype α] [Nonempty α] (μ : Law α) :
    Close ((unif α).ex fun a => shortfall (Fintype.card α * μ.mass a)) μ (unif α) := by
  refine Cryptography.close_of_mass_ratio (fun _ _ => posPart_nonneg _) fun a _ => ?_
  rw [mass_unif, mul_one_div, div_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos)]
  exact sub_le_comm.1 (mul_comm (μ.mass a) _ ▸ le_posPart _)

/-! ## Strategies -/

/-- A way of asking `q` distinct queries, each of which depends only on the earlier answers. -/
structure Strategy (Q R : Type) (q : ℕ) where
  /-- The queries that are asked if the answers are `ω`. -/
  query : (ω : Fin q → R) → Fin q → Q
  distinct : ∀ ω, Injective (query ω)
  adaptive : ∀ i, DependsOn (query · i) (Set.Iio i)

namespace Strategy

/-- Queries that are fixed in advance. -/
def fixed {x : Fin q → Q} (h : Injective x) : Strategy Q R q := ⟨fun _ => x, fun _ => h, fun _ _ _ _ => rfl⟩

/-- Ask `x`, and go on according to the answer. -/
def cons (x : Q) (s : R → Strategy Q R q) (new : ∀ r ω i, (s r).query ω i ≠ x) : Strategy Q R (q + 1) where
  query ω := Fin.cons x ((s (ω 0)).query (Fin.tail ω))
  distinct ω := Fin.cons_injective_of_injective (fun ⟨_, e⟩ => new _ _ _ e) ((s _).distinct _)
  adaptive i ω ω' h := by
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      simp only [Fin.cons_succ, h 0 i.succ_pos]
      exact (s _).adaptive i fun k hk => h k.succ (Fin.succ_lt_succ_iff.2 hk)

/-- The strategy receives the answers `ω` from the oracle `O`. -/
def Receives (s : Strategy Q R q) (O : Q → R) (ω : Fin q → R) : Prop := ∀ i, O (s.query ω i) = ω i

theorem Receives.unique {s : Strategy Q R q} {O : Q → R} {ω ω' : Fin q → R} (h : s.Receives O ω) (h' : s.Receives O ω') :
    ω = ω' := by
  funext i
  induction i using WellFoundedLT.induction with
  | _ i earlier => rw [← h i, ← h' i]; exact congrArg O (s.adaptive i earlier)

end Strategy

variable [Fintype Q]

/-- If the answers on `K` are known, an algorithm may as well begin with a query outside `K`. -/
private theorem exists_new_query {D : QueryAlg Q R α} (hD : D.AtMost (q + 1)) {K : Finset Q} (room : K.card < Fintype.card Q)
    (known : Q → R) : ∃ x ∉ K, ∃ next : R → QueryAlg Q R α, (∀ r, (next r).AtMost q) ∧
      ∀ O : Q → R, (∀ y ∈ K, O y = known y) → D.run O = (next (O x)).run O := by
  obtain ⟨new, -, hnew⟩ := exists_mem_notMem_of_card_lt_card (t := univ) room
  cases D with
  | ret a => exact ⟨new, hnew, fun _ => .ret a, fun _ => QueryAlg.atMost_ret a, fun _ _ => rfl⟩
  | ask x next =>
    by_cases old : x ∈ K
    · exact ⟨new, hnew, fun _ => next (known x), fun _ => hD _, fun O hO => by rw [QueryAlg.run_ask, hO x old]⟩
    · exact ⟨x, old, next, hD, fun _ _ => rfl⟩

/-- The output of an algorithm is a function of the answers to a strategy, which can avoid a set `K` of known queries. -/
theorem exists_strategy {D : QueryAlg Q R α} (hD : D.AtMost q) (K : Finset Q) (room : K.card + q ≤ Fintype.card Q)
    (known : Q → R) : ∃ (s : Strategy Q R q) (output : (Fin q → R) → α), (∀ ω i, s.query ω i ∉ K) ∧
      ∀ O : Q → R, (∀ y ∈ K, O y = known y) → ∃ ω, s.Receives O ω ∧ D.run O = output ω := by
  classical
  induction q generalizing D K known with
  | zero =>
    cases D with
    | ret a =>
      exact ⟨.fixed (x := Fin.elim0) fun i => i.elim0, fun _ => a, fun _ i => i.elim0,
        fun _ _ => ⟨Fin.elim0, fun i => i.elim0, rfl⟩⟩
    | ask => exact hD.elim
  | succ q ih =>
    obtain ⟨x, new, next, short, same⟩ := exists_new_query hD (K := K) (by omega) known
    choose s output avoids correct using fun r =>
      ih (short r) (insert x K) (by rw [card_insert_of_notMem new]; omega) (update known x r)
    simp only [mem_insert, not_or] at avoids
    refine ⟨.cons x s fun r ω i => (avoids r ω i).1, fun ω => output (ω 0) (Fin.tail ω),
      fun ω => Fin.cases new fun i => (avoids _ _ i).2, fun O hO => ?_⟩
    obtain ⟨ω, receives, e⟩ := correct (O x) O (by grind)
    exact ⟨Fin.cons (O x) ω, Fin.cases rfl receives, (same O hO).trans e⟩

/-- **Lemma 5.1 against a random function:** the advantage is at most the mean shortfall, over uniform answers. -/
theorem queryIndist_of_strategies [Fintype R] [Nonempty R] {real : Law (Q → R)} {ε : ℝ} (room : q ≤ Fintype.card Q)
    (h : ∀ s : Strategy Q R q,
      ((unif (Fin q → R)).ex fun ω => shortfall (Fintype.card R ^ q * real.pr (s.Receives · ω))) ≤ ε) :
    QueryIndist q ε real (randomOracle Q R) := by
  intro D hD
  obtain ⟨s, output, -, correct⟩ := exists_strategy hD ∅ (by simpa using room) (Classical.arbitrary _)
  choose answers receives same using fun O => correct O (by simp)
  have mass (μ : Law (Q → R)) ω : (μ.map answers).mass ω = μ.pr (s.Receives · ω) :=
    μ.pr_congr (E := (answers · = ω)) fun O => ⟨fun e => e ▸ receives O, (receives O).unique⟩
  have ideal : (randomOracle Q R).map answers = unif (Fin q → R) := Law.eq_unif_of_mass_eq fun ω ω' => by
    simp only [mass, Strategy.Receives, pr_fun_forall_eq (s.distinct _)]
  have close : Close ε (real.map answers) ((randomOracle Q R).map answers) :=
    ideal ▸ (close_unif_shortfall _).mono (by simpa only [mass, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using h s)
  simpa only [QueryAlg.advantage, same, Law.pr_map] using close (output · = true)

end LubyRackoffSix
