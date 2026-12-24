import MatchingSDP.Grigoriev
import MatchingSDP.MaxCSP.Instances
import Shared.Probability.Concentration.Hoeffding
import Shared.ProofSystems.Expansion.Basic
import Shared.ProofSystems.RandomCNF.Expansion
import Shared.ProofSystems.RandomCNF.Law

/-!
# The instances of Grigoriev and Schoenebeck

The paper cites this theorem, and we prove it. Take a random instance whose number of constraints is a large constant
times the number of variables. No assignment does much better on it than a random one, by Hoeffding's inequality. Yet
its constraints expand, so by Grigoriev's lemma a pseudo-expectation of linear degree believes that every constraint has
an odd number of true literals. It then believes that the instance is satisfied, whether as Max-3XOR or as Max-3SAT.
-/

noncomputable section

namespace MatchingSDP

open Finset Filter Cube ProofSystems ProofSystems.RandomCNF

variable {n m k : ℕ} {P : Predicate}

/-- The probability that random bits satisfy `P`. -/
def Predicate.density (P : Predicate) : ℝ := (unif (Fin 3 → Bool)).ex P.indicator

theorem density_eq (P : Predicate) : P.density = #{b | P b} / 8 := by
  simp [Predicate.density, Predicate.indicator, ex_unif]

theorem density_xor3 : xor3.density = 1 / 2 := by
  rw [density_eq, show #{b | xor3 b} = 4 by decide]; norm_num

theorem density_or3 : or3.density = 7 / 8 := by
  rw [density_eq, show #{b | or3 b} = 7 by decide]; norm_num

/-- The constraint with the literals of a clause. Random instances are drawn as random 3-CNFs. -/
def Constraint.ofClause (c : ProperClause n 3) : Constraint n := ⟨⟨fun i => (c.1 i).1, c.2⟩, fun i => (c.1 i).2⟩

/-- The instance with the literals of a 3-CNF. -/
def Instance.ofSample (ω : Sample n 3 m) : Instance n := List.ofFn fun j => .ofClause (ω j)

/-! ## No assignment is good -/

/-- At any fixed assignment, the literals of a random constraint are uniform bits, since their signs are. -/
theorem law_literals [Nonempty (ProperClause n 3)] (x : Fin n → Bool) :
    (law fun c : ProperClause n 3 => (Constraint.ofClause c).literals x) = unif (Fin 3 → Bool) := by
  refine law_eq_unif_of_symm fun a b => ?_
  let flip (c : ProperClause n 3) : ProperClause n 3 := ⟨fun i => ((c.1 i).1, (c.1 i).2 ^^ (a i ^^ b i)), c.2⟩
  have twice (c : ProperClause n 3) : flip (flip c) = c := by
    simp only [flip, Bool.xor_assoc _ (a _ ^^ b _), Bool.xor_self, Bool.xor_false]
  have bit : ∀ x s a b : Bool, (x == (s ^^ (a ^^ b))) = a ↔ (x == s) = b := by decide
  exact ⟨⟨flip, flip, twice, twice⟩, fun c => by rw [funext_iff, funext_iff]; exact forall_congr' fun i => bit ..⟩

/-- Hoeffding's inequality, with a union bound over the assignments. -/
theorem pr_exists_good_assignment_le [Nonempty (ProperClause n 3)] (P : Predicate) {ε : ℝ} (hε : 0 ≤ ε) :
    ((unif (Sample n 3 m)).pr fun ω => ∃ x, P.density + ε < value P (.ofSample ω) x) ≤
      2 ^ n * Real.exp (-(2 * m * ε ^ 2)) := by
  refine (Law.pr_exists_le_card_mul_const _ (p := Real.exp (-(2 * m * ε ^ 2))) fun x => ?_).trans_eq (by simp)
  have hoeffding := Law.hoeffding_mean_upper (Fin m) (unif (ProperClause n 3))
    (fun c => P.indicator ((Constraint.ofClause c).literals x)) (l := 0) (u := 1)
    (fun c => by unfold Predicate.indicator; split_ifs <;> norm_num) hε
  rw [ex_unif_comp (law_literals x), ← unif_fun] at hoeffding
  simp only [Fintype.card_fin, sub_zero, one_pow, div_one] at hoeffding
  exact (Law.pr_mono _ fun ω good => (good.trans_eq (value_ofFn ..)).le).trans hoeffding

/-- With positive probability, a random instance expands and has no good assignment. -/
theorem exists_expanding_sample (P : Predicate) {ε : ℝ} (hε : 0 < ε) :
    ∃ α > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∃ m > 0, ∃ ω : Sample n 3 m,
      ω.toCNF.BoundaryExpands (α * n) (1 / 2) ∧ ∀ x, value P (.ofSample ω) x ≤ P.density + ε := by
  obtain ⟨Δ, hΔ⟩ := exists_nat_gt (1 / ε ^ 2)
  have Δ_pos : (0 : ℝ) < Δ := lt_trans (by positivity) hΔ
  obtain ⟨α, hα, expands⟩ := exists_tendsto_boundaryExpands (k := 3) (c := 1 / 2) (by norm_num) (by norm_num) Δ_pos
  have rare : Tendsto (fun n : ℕ => (2 * Real.exp (-(2 * Δ * ε ^ 2))) ^ n) atTop (nhds 0) := by
    refine tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ?_
    rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (2 * Δ * ε ^ 2), (div_lt_iff₀ (by positivity)).1 hΔ]
  refine ⟨α, hα, ?_⟩
  filter_upwards [rare.eventually_lt (expands (Δ * ·) (by simp)) zero_lt_one, eventually_ge_atTop 3] with n likely hn
  have := nonempty_properClause hn
  rw [prob_eq_pr_unif, mul_pow, ← Real.exp_nat_mul] at likely
  have unlikely := pr_exists_good_assignment_le (n := n) (m := Δ * n) P hε.le
  obtain ⟨ω, -, expanding, sound⟩ :=
    Law.exists_of_pr_lt _ ((unlikely.trans_eq (by congr 2; push_cast; ring)).trans_lt likely)
  exact ⟨Δ * n, Nat.mul_pos (mod_cast Δ_pos) (by omega), ω, expanding, by simpa using sound⟩

/-! ## A pseudo-expectation believes otherwise -/

/-- The equations which say that each constraint has an odd number of true literals. -/
def xorSystem (C : Fin m → Constraint n) : ParitySystem (Fin m) (Fin n) where
  vars j := univ.map (C j).var
  parity j := #{i | (C j).sign i}

theorem xorSystem_holds (C : Fin m → Constraint n) (j : Fin m) (x : Fin n → Bool) :
    (xorSystem C).Holds j x ↔ xor3 ((C j).literals x) := by
  have table : ∀ y s : Fin 3 → Bool, (#{i | y i} : ZMod 2) = #{i | s i} ↔ xor3 fun i => y i == s i := by decide
  rw [ParitySystem.Holds, xorSystem, filter_map, card_map]
  exact table (fun i => x ((C j).var i)) _

/-- A variable that occurs in exactly one of some constraints remains in the sum of their equations. -/
theorem expands_xorSystem {ω : Sample n 3 m} (h : ω.toCNF.BoundaryExpands (16 * k) (1 / 2)) :
    (xorSystem fun j => .ofClause (ω j)).Expands (8 * k) k := by
  set Φ := xorSystem fun j => .ofClause (ω j)
  have wide (T : Finset (Fin m)) (small : #T ≤ 16 * k) : #T ≤ 2 * #(Φ.boundary T) := by
    let R : CNF (Fin n) := ((List.finRange m).filter (· ∈ T)).map fun j => List.ofFn (ω j).1
    have count (p : Clause (Fin n) → Bool) : R.countP p = #{j ∈ T | p (List.ofFn (ω j).1)} := by
      rw [List.countP_map, List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup (((List.nodup_finRange m).filter _).filter _)]
      exact congrArg card (Finset.ext fun j => by simp [-List.ofFn_succ, and_comm])
    have length : R.length = #T := by simpa using count fun _ => true
    have sublist : R.Sublist ω.toCNF := by rw [Sample.toCNF, List.ofFn_eq_map]; exact List.filter_sublist.map _
    have vars (j : Fin m) : Clause.vars (List.ofFn (ω j).1) = Φ.vars j := by
      ext i; simp [Φ, xorSystem, Constraint.ofClause, Clause.vars, -List.ofFn_succ]
    have remain : R.boundary ⊆ Φ.boundary T := fun i once => by
      simp only [CNF.mem_boundary, count, vars, decide_eq_true_eq] at once
      simp [once]
    have := h R sublist (by rw [length]; exact_mod_cast small)
    have : R.length ≤ 2 * #R.boundary := by exact_mod_cast (by linarith : (R.length : ℝ) ≤ 2 * #R.boundary)
    have := card_le_card remain
    omega
  exact ⟨fun T small empty => by simpa [empty] using wide T (by omega), fun T small narrow => by grind [wide T]⟩

/-- If the parity equations expand, Grigoriev's functional believes that all the constraints hold, for every predicate
that follows from an odd number of true literals. -/
theorem one_le_functional_value (hP : ∀ b, xor3 b → P b) {C : Fin m → Constraint n} (hm : 0 < m) {t : ℕ}
    (h : (xorSystem C).Expands t k) (ht : 1 ≤ t) (hk : 3 ≤ k) :
    1 ≤ (xorSystem C).functional t (value P (List.ofFn C)) := by
  set pE := (xorSystem C).functional t
  -- The indicator of `P` exceeds that of the equation by a function with values 0 and 1, which is its own square.
  have believes (j : Fin m) : 1 ≤ pE fun x => P.indicator ((C j).literals x) := by
    have square : (fun x => P.indicator ((C j).literals x) - xor3.indicator ((C j).literals x)) ^ 2 =
        (fun x => P.indicator ((C j).literals x)) - fun x => if (xorSystem C).Holds j x then 1 else 0 := by
      funext x
      simp only [Pi.pow_apply, Pi.sub_apply, Predicate.indicator, xorSystem_holds]
      grind
    have := h.isPseudoExpectation.sq_nonneg _ (((C j).degreeLE fun b => P.indicator b - xor3.indicator b).mono hk)
    rwa [square, map_sub, h.functional_holds ht, sub_nonneg] at this
  have average : value P (List.ofFn C) = (m : ℝ)⁻¹ • ∑ j, fun x => P.indicator ((C j).literals x) :=
    funext fun x => by simp [value_ofFn, div_eq_inv_mul]
  rw [average, map_smul, map_sum, smul_eq_mul, le_inv_mul_iff₀ (mod_cast hm)]
  simpa using sum_le_sum fun j (_ : j ∈ univ) => believes j

/-- If the parity equations expand, no two of them have the same variables. -/
theorem ofFn_mem_simpleInstances {C : Fin m → Constraint n} (hm : 0 < m) {t : ℕ} (h : (xorSystem C).Expands t k)
    (ht : 1 ≤ t) : List.ofFn C ∈ simpleInstances n := by
  refine ⟨by simpa using hm.ne', List.pairwise_ofFn.2 fun i j lt same => lt.ne ?_⟩
  refine singleton_injective (h.boundary_injective (T := {i}) (T' := {j}) ht ht ?_)
  rw [ParitySystem.boundary_singleton, ParitySystem.boundary_singleton]
  exact coe_injective (by simpa [xorSystem] using same)

/-- **The theorem of Grigoriev and Schoenebeck.** On every large number of variables there is a simple instance on which
no assignment does much better than a random one, while a pseudo-expectation of linear degree gives it the full
value. -/
theorem grigoriev_schoenebeck (hP : ∀ b, xor3 b → P b) {ε : ℝ} (hε : 0 < ε) :
    ∃ a > 0, ∀ᶠ v : ℕ in atTop, ∃ I ∈ simpleInstances v, (∀ x, value P I x ≤ P.density + ε) ∧
      ∃ pE, IsPseudoExpectation pE (v / a) ∧ 1 ≤ pE (value P I) := by
  obtain ⟨α, hα, samples⟩ := exists_expanding_sample P hε
  obtain ⟨a, ha⟩ := exists_nat_gt (16 / α)
  have a_pos : 0 < a := by exact_mod_cast lt_trans (by positivity : (0 : ℝ) < 16 / α) ha
  refine ⟨a, a_pos, ?_⟩
  filter_upwards [samples, eventually_ge_atTop (3 * a)] with v ⟨m, hm, ω, expanding, sound⟩ hv
  have three : 3 ≤ v / a := (Nat.le_div_iff_mul_le a_pos).2 hv
  have radius : 16 * (v / a : ℕ) ≤ α * v :=
    calc 16 * ((v / a : ℕ) : ℝ) ≤ α * a * (v / a : ℕ) := by gcongr; exact ((div_lt_iff₀' hα).1 ha).le
      _ ≤ α * v := by rw [mul_assoc]; gcongr; exact_mod_cast Nat.mul_div_le v a
  have expands := expands_xorSystem (expanding.mono radius le_rfl)
  exact ⟨_, ofFn_mem_simpleInstances hm expands (by omega), sound, _, expands.isPseudoExpectation,
    one_le_functional_value hP hm expands (by omega) three⟩

end MatchingSDP
