import OwnKey.Ideal.ManyGames
import OwnKey.Ideal.UnionBounds
import OwnKey.Statements.Assumptions
import Shared.Complexity.Math.Sizes
import Shared.Cryptography.Ideal.RandomOracle
import Shared.Cryptography.Pseudorandom.LazyCircuits
import Shared.Probability.Part

/-! # A random function is circular correlation robust

This file tests the definition, and is not in the paper. The attackers depend on H and have gates for it. The proof has
the three steps of Proposition 10.1. -/

noncomputable section
namespace OwnKey
open Complexity Cryptography Function

variable {n q S T b : ℕ}

/-- **One game.** Fix the values of H in τ. The points xᵢ ⊕ k are rarely among those that are fixed or asked for, and
otherwise the values there may as well be fresh. -/
theorem close_labels {τ : List (Str n × Str n)} (possible : Possible (unif (Str n → Str n)) τ) {x : Fin q → Str n}
    (distinct : Injective x) (mask : Str n → Fin q → Str n) {D : (Str n → Str n) → (Fin q → Str n) → F2}
    (queries : ∀ v, HasQueries (D · v) T) :
    Close ((τ.length + T) * q / 2 ^ n)
      ((given (unif _) τ).bind fun H => (law fun (k : Str n) i => H (x i + k) + mask k i).map (D H))
      ((given (unif _) τ).bind fun H => law (D H)) := by
  classical
  choose B few runs using queries
  let μ := given (unif (Str n → Str n)) τ
  let seen (H : Str n → Str n) (v : Fin q → Str n) : List (Str n) := τ.map Prod.fst ++ (B v).asked H
  let Hit (H : Str n → Str n) (v : Fin q → Str n) (k : Str n) : Prop := ∃ a ∈ seen H v, ∃ i, x i + k = a
  refine close_of_pr_le fun event => ?_
  have fixed_key (k : Str n) : (μ.pr fun H => event (D H fun i => H (x i + k) + mask k i)) ≤
      μ.ex fun H => (unif _).pr fun v => event (D H v) ∨ Hit H v k := by
    by_cases old : ∃ i, x i + k ∈ τ.map Prod.fst
    · obtain ⟨i, old⟩ := old
      exact (Law.pr_le_one ..).trans <| μ.const_le_ex fun H =>
        (Law.pr_eq_one _ fun v => .inr ⟨_, List.mem_append_left _ old, i, rfl⟩).ge
    obtain ⟨H₀, -, agrees⟩ := possible
    have points : Injective fun i => x i + k := (add_left_injective k).comp distinct
    let fix (H : Str n → Str n) (a : Str n) := if a ∈ τ.map Prod.fst then H₀ a else H a
    have given_eq : μ = law fix := by
      simp only [μ]
      rw [law, unif_fun, given_pi (by simp) agrees]
    rw [given_eq]
    conv_lhs => rw [(isPart_extend points).law_eq fix, Law.pr_bind]
    refine Law.ex_mono (unif _) fun H => le_of_le_of_eq ?_
      (pr_unif_comp (law_add_right (mask k)) fun v => event (D (fix H) v) ∨ Hit (fix H) v k)
    refine Law.pr_mono (unif _) fun y happens => or_iff_not_imp_right.2 fun unseen => ?_
    have values : (fun i => fix (extend (fun i => x i + k) y H) (x i + k) + mask k i) = y + mask k :=
      funext fun i => by simp only [fix, ite_eq_right (not_exists.1 old i), points.extend_apply, Pi.add_apply]
    have same_run : (B (y + mask k)).run (fix (extend (fun i => x i + k) y H)) = (B (y + mask k)).run (fix H) :=
      QueryAlg.run_congr fun a asked => by
        simp only [fix, extend_apply' _ _ _ fun ⟨i, same⟩ => unseen ⟨a, List.mem_append_right _ asked, i, same⟩]
    simp only [runs] at same_run
    beta_reduce at happens
    rwa [values, same_run] at happens
  have rarely_hit (H : Str n → Str n) :
      ((unif (Str n)).ex fun k => (unif _).pr (Hit H · k)) ≤ (τ.length + T) * q / 2 ^ n := by
    refine (Law.ex_comm ..).trans_le (Law.ex_le_const _ fun v => ?_)
    have short : ((seen H v).length : ℝ) ≤ τ.length + T := by simpa [seen] using (few v).length_le H
    refine (pr_exists_mem_list_le _ fun a => Law.pr_exists_le_card_mul_const _ fun i =>
      (pr_eq_of_unif (law_add_left (x i)) a).le).trans ?_
    rw [Fintype.card_fin, show (Fintype.card (Str n) : ℝ) = 2 ^ n by simp, mul_one_div, mul_div_assoc]
    gcongr
  calc _ = (unif (Str n)).ex fun k => μ.pr fun H => event (D H fun i => H (x i + k) + mask k i) :=
        Law.ex_comm μ (unif _) _
    _ ≤ (unif (Str n)).ex fun k => μ.ex fun H => ((unif _).pr fun v => event (D H v)) + (unif _).pr (Hit H · k) :=
        Law.ex_mono _ fun k => (fixed_key k).trans (μ.ex_mono fun H => Law.pr_or_le ..)
    _ ≤ μ.ex fun H => ((unif _).pr fun v => event (D H v)) + (τ.length + T) * q / 2 ^ n :=
        (Law.ex_comm ..).trans_le <| μ.ex_mono fun H => by
          simp only [Law.ex_add, Law.ex_const]
          linarith [rarely_hit H]
    _ = _ := by rw [Law.ex_add, Law.ex_const]; rfl

/-- A fixed test has an advantage above 1/S for very few H. -/
theorem one_test_of_function (pos : 0 < S) (few : q ≤ S) {x : Fin q → Str n} (distinct : Injective x)
    (mask : Str n → Fin q → Str n) {D : (Str n → Str n) → (Fin q → Str n) → F2} (queries : ∀ v, HasQueries (D · v) T)
    (room : (3 * S * (b + 1) * (S + T) + T) * S * (2 * S) ≤ 2 ^ n) :
    ((unif (Str n → Str n)).pr fun H => 1 / S <
      |(law fun (k : Str n) i => H (x i + k) + mask k i).pr (D H · = 1) - (unif _).pr (D H · = 1)|) ≤ 1 / 2 ^ b := by
  have real : IsExperiment (fun H => (law fun (k : Str n) i => H (x i + k) + mask k i).map (D H)) (S + T) :=
    ⟨_, unif (Str n), _, fun k => ((HasQueries.pi fun i => (HasQueries.query (x i + k)).map (· + mask k i)).bind
      queries).mono (by simpa using few), fun _ => rfl⟩
  have ideal : IsExperiment (fun H => law (D H)) (S + T) :=
    ⟨_, unif _, _, fun v => (queries v).mono (Nat.le_add_left ..), fun _ => rfl⟩
  refine many_games pos real ideal fun τ short possible => (close_labels possible distinct mask queries).mono ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast le_trans (by gcongr : (τ.length + T) * q * (2 * S) ≤ _) room

/-- There are few lists of blocks and few circuits, so nearly every H resists them all. -/
theorem all_tests_of_function {M : ℕ} (pos : 0 < S) (large : 8 ≤ M) (n_le : n ≤ M) (S_le : S ≤ M ^ 11)
    (room : M ^ 80 ≤ 2 ^ n) :
    ((unif (Str n → Str n)).pr fun H => ¬CircularCorrelationRobustWithGates H S) ≤ 1 / 2 ^ n := by
  have lists {q : ℕ} (few : q ≤ S) :
      Describable (fun p : (Fin q → Str n) × (Fin q → F2) => Injective p.1) (S * n + S) :=
    .of_code id (by simp; gcongr) fun p _ => ⟨p, rfl⟩
  have circuits {q : ℕ} (few : q ≤ S) := describable_oracleCircuit (Q := Str n) (R := Str n) (X := Fin q → Str n)
    (S := S * n) (w := S * n + n + S * n + 5) (by simp; gcongr)
  have rare := (describable_le S).union_bound (t := n) fun q few => (lists few).union_bound fun p distinct =>
    (circuits few).union_bound fun D small => one_test_of_function pos few distinct (fun k i => p.2 i • k)
      (small.exists_queryAlg id) <| le_trans (by
        simp only [len_fun, len_F2, Fintype.card_fin]
        monomial_bound large) room
  refine le_trans (Law.pr_mono _ fun H broken => ?_) rare
  simp only [CircularCorrelationRobustWithGates, not_forall, not_le] at broken
  obtain ⟨q, few, x, bits, distinct, D, small, wins⟩ := broken
  exact ⟨q, few, (x, bits), distinct, D, small, wins⟩

/-- A test need not use its gates for H. -/
theorem CircularCorrelationRobustWithGates.robust {H : Str n → Str n} (secure : CircularCorrelationRobustWithGates H S)
    (pos : 0 < n) : CircularCorrelationRobust H S := fun q few x bits distinct D small =>
  secure q few x bits distinct (fun _ => D) (small.hasOracleCirc.mono (Nat.le_mul_of_pos_right S pos))

end OwnKey
