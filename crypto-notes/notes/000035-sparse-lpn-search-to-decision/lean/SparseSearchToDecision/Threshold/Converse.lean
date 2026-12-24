import Shared.Probability.Concentration.Hoeffding
import SparseSearchToDecision.Parameters.Advantage
import SparseSearchToDecision.Recovery.Basic
import SparseSearchToDecision.Statements

/-!
# Pseudorandom means one-way

This is the easy direction. A solver gives a distinguisher, which checks that the solver's string explains clearly more
than half of the labels. With many more than `n` uniform labels, it is unlikely that any of the `2 ^ n` strings does.
-/

noncomputable section
namespace SparseSearchToDecision
open Complexity Cryptography Filter Finset

variable {n m k : ℕ} {σ ε η η₀ : ℝ}

/-- Under the predicate `Q`, the string `x` gives at least a fraction `1 / 2 + ε` of the labels. -/
def Explains (Q : Str k → F2) (ε : ℝ) (seen : Samples n m k) (x : Str n) : Prop :=
  m * (1 / 2 + ε) ≤ #{i | localFunction Q seen.1 x i = seen.2 i}

theorem pr_uniform_explained_le (A : Law (Tuples n m k)) (Q : Str k → F2) (nonneg : 0 ≤ ε) :
    ((A.prod (unif (Str m))).pr fun seen => ∃ x, Explains Q ε seen x) ≤ 2 ^ n * Real.exp (-(2 * m * ε ^ 2)) := by
  have each (G : Tuples n m k) (x : Str n) :
      ((unif (Str m)).pr fun y => Explains Q ε (G, y) x) ≤ Real.exp (-(2 * m * ε ^ 2)) := by
    rw [unif_fun]
    simpa only [card_univ, Fintype.card_fin, Explains] using
      Law.hoeffding_count_upper (p := 1 / 2) (fun _ : Fin m => unif F2) univ (fun i y => localFunction Q G x i = y)
        (fun i _ => by simp [eq_comm (a := localFunction Q G x i), pr_unif_eq]) nonneg
  rw [Law.pr_prod]
  exact A.ex_le_const fun G => (Law.pr_exists_le_card_mul_const _ (each G)).trans_eq (by simp)

/-- A small circuit checks whether a string explains the labels. -/
theorem exists_explanation_check (Q : Str k → F2) (ε : ℝ) {T : ℕ} (two : 2 ≤ T) (n_le : n ≤ T) (m_le : m ≤ T) :
    ∃ check : Samples n m k × Str n → F2, HasCirc check (T ^ (3 * k + 40)) ∧
      ∀ seen x, check (seen, x) = 1 ↔ Explains Q ε seen x := by
  classical
  have outputs := (Recovery.hasCirc_localFunction Q two n_le m_le).comp_proj
    (f := fun w : Samples n m k × Str n => (w.1.1, w.2)) (by fun_prop)
  have agrees (i : Fin m) := HasCirc.op (fun a b => if a = b then 1 else 0) ((IsProj.apply i).comp_circ outputs)
    (IsProj.hasCirc (s := 0) (f := fun w : Samples n m k × Str n => w.1.2 i) (by fun_prop))
  have circuit := hasCirc_count agrees le_rfl fun j => if m * (1 / 2 + ε) ≤ j then 1 else 0
  refine ⟨_, circuit.mono ?_, fun seen x => by simp [Explains]⟩
  rw [Fintype.card_fin]
  pow_bound

theorem eventually_union_bound_small (one_lt : 1 < σ) (pos : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 2 ^ n * Real.exp (-(2 * power n σ * ε ^ 2)) ≤ 1 / 8 := by growth

/-- If the labels are pseudorandom, then a small circuit rarely finds a string that explains them. -/
theorem PseudorandomAt.rarely_explained {P : ℕ → Predicate k} (h : PseudorandomAt P σ) (one_lt : 1 < σ)
    (Q : Str k → F2) (pos : 0 < ε) (c : ℕ) :
    ∀ᶠ n in atTop, ∀ [NeZero n] (solver : Samples n (power n σ) k → Str n), HasCirc solver (n ^ c) →
      ((planted (hypergraphs k σ .distinct n) (P n)).pr fun seen => Explains Q ε seen (solver seen)) ≤ 1 / 4 := by
  obtain ⟨δ, δ_pos, pseudorandom⟩ := h
  obtain ⟨e, lt⟩ := exists_nat_gt σ
  have few : ∀ᶠ n in atTop, power n σ ≤ n ^ e := by growth
  have weak : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-δ) ≤ 1 / 8 := by growth
  filter_upwards [pseudorandom (c + e * (3 * k + 40) + 1), few, eventually_ge_atTop 2, weak,
    eventually_union_bound_small one_lt pos] with n pseudorandom m_le two weak unlikely _ solver circuit
  have n_le := (le_power one_lt.le n).trans m_le
  obtain ⟨check, small, checks⟩ := exists_explanation_check Q ε (two.trans n_le) n_le m_le
  have advantage := pseudorandom (fun seen => check (seen, solver seen)) ((circuit.share small).mono (by pow_bound))
  simp only [checks, planted_map_fst] at advantage
  have null : (((hypergraphs k σ .distinct n).prod (unif _)).pr fun seen => Explains Q ε seen (solver seen)) ≤ 1 / 8 :=
    (Law.pr_mono _ fun seen explains => ⟨_, explains⟩).trans ((pr_uniform_explained_le _ Q pos.le).trans unlikely)
  linarith [(abs_le.1 advantage).2]

/-- A pseudorandom generator with polynomial stretch is one-way, since a preimage explains all the labels. -/
theorem PseudorandomAt.oneWayAt {P : Str k → F2} (h : PseudorandomAt (fun _ => deterministic P) σ)
    (one_lt : 1 < σ) : OneWayAt P σ := by
  intro c
  filter_upwards [h.rarely_explained one_lt P one_half_pos c] with n rarely _ inverter circuit
  refine le_trans ?_ ((rarely inverter circuit).trans (by norm_num))
  simp only [planted, plantedLocal, deterministic, Law.pi_pure, Law.map_pure, Law.bind_pure_comp, Law.pr_bind,
    Law.pr_map]
  refine Law.ex_mono _ fun G => Law.pr_mono _ fun x preimage => ?_
  change Explains P (1 / 2) (G, localFunction P G x) (inverter (G, localFunction P G x))
  rw [Explains, add_halves]
  simp [preimage]

/-! ## Sparse LPN -/

/-- The key of sparse LPN almost always explains the labels. -/
theorem pr_key_not_explains_le (A : Law (Tuples n m k)) (nonneg : 0 ≤ η) (le : η ≤ η₀) (lt_half : η₀ < 1 / 2) :
    ((plantedLocal A (noisyXor η)).pr fun w => ¬Explains (fun z => ∑ j, z j) ((1 - 2 * η₀) / 4) w.1 w.2) ≤
      Real.exp (-(2 * m * ((1 - 2 * η₀) / 4) ^ 2)) := by
  have correct (z : Str k) : ((noisyXor η z).pr fun y => ∑ j, z j = y) = 1 - η := by
    rw [noisyXor, Law.pr_map, ← ex_ind, ex_bernoulliBit nonneg (by linarith)]
    simp
  simp only [plantedLocal, Law.pr_bind, Law.pr_map]
  refine A.ex_le_const fun G => Law.ex_le_const _ fun x => ?_
  have hoeffding := Law.hoeffding_count_lower (p := 1 - η₀) (ε := (1 - 2 * η₀) / 4)
    (fun i : Fin m => noisyXor η fun j => x (G i j)) univ (fun i y => localFunction (fun z => ∑ j, z j) G x i = y)
    (fun i _ => (sub_le_sub_left le 1).trans (correct _).ge) (by linarith)
  rw [card_univ, Fintype.card_fin] at hoeffding
  exact (Law.pr_mono _ fun y few => (not_le.1 few).le.trans_eq (by ring)).trans hoeffding

/-- For even `k`, the complement of the key has the same parities. -/
theorem IsKey.same_parities {x y : Str n} (h : IsKey k x y) (G : Tuples n m k) :
    localFunction (fun z => ∑ j, z j) G y = localFunction (fun z => ∑ j, z j) G x := by
  obtain rfl | ⟨even, rfl⟩ := h
  · rfl
  · exact funext fun i => by simp [localFunction, sum_add_distrib, ZMod.natCast_eq_zero_iff_even.2 even]

/-- If the samples of sparse LPN are pseudorandom, then the key is hard to find. -/
theorem PseudorandomAt.searchHard {η : ℕ → ℝ} (h : PseudorandomAt (k := k) (noisyXor ∘ η) σ) (one_lt : 1 < σ)
    (bounded : BoundedNoise η) : SearchHard (hypergraphs k σ) η := by
  obtain ⟨η₀, lt_half, bounded⟩ := bounded
  intro c
  have pos : 0 < (1 - 2 * η₀) / 4 := by linarith
  filter_upwards [h.rarely_explained one_lt (fun z => ∑ j, z j) pos c, eventually_union_bound_small one_lt pos, bounded]
    with n rarely unlikely ⟨nonneg, le⟩ _ solver circuit
  have noisy := (pr_key_not_explains_le (hypergraphs k σ .distinct n) nonneg le lt_half).trans
    ((le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ one_le_two)).trans unlikely)
  calc recoveryProb (hypergraphs k σ .distinct n) (η n) (deterministic solver)
      = (plantedLocal (hypergraphs k σ .distinct n) (noisyXor (η n))).pr fun w => IsKey k w.2 (solver w.1) := rfl
    _ ≤ 1 / 4 + 1 / 8 := by
        refine le_trans ?_ (add_le_add (rarely solver circuit) noisy)
        rw [planted, Law.pr_map]
        exact Law.pr_le_add _ fun w found => by simpa only [Explains, found.same_parities] using em _
    _ ≤ 1 / 2 := by norm_num

end SparseSearchToDecision
