import SearchToDecision.Solvers.BlackBox
import SearchToDecision.Circuits.Echelon
import SearchToDecision.Codes.RandomCodes

/-!
# A solver is a distinguisher (the easy direction of Corollary 1.3)

Run the solver and verify its answer. Two independent codes are almost never equivalent, because there are only `2^O(n log n)`
monomial maps and `2^Ω(n²)` codes.
-/

noncomputable section
namespace SearchToDecision
open Complexity Filter Matrix LinearCode
open Fintype (card)

variable {F : Type} [Field F] [Fintype F] {n k : ℕ} {S p R : ℝ}

/-- All codes of dimension `k` are equally likely. -/
theorem mass_randomCode (le : k ≤ n) (C : LinearCode F (Fin n)) :
    (randomCode F n k).mass C = if dim C = k then 1 / (Nat.card {C : LinearCode F (Fin n) // dim C = k} : ℝ) else 0 := by
  have some : (Nat.card (LinearCode F (Fin n)) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [randomCode, Law.mass_cond (pr_dim_pos le), mass_unif', pr_unif', div_div_div_cancel_right₀ some]

variable (F n k) in
/-- The probability that two independent codes happen to be equivalent. -/
def coincidence : ℝ := (independentCodes F n k).pr fun pair => ∃ g : MonomialMap F (Fin n), g.image pair.1 = pair.2

theorem coincidence_le (le : k ≤ n) : coincidence F n k ≤ (n * card F) ^ n / 2 ^ (k * (n - k)) := by
  have := Fintype.ofFinite (MonomialMap F (Fin n))
  have maps : card (MonomialMap F (Fin n)) ≤ (n * card F) ^ n := by
    simpa using Fintype.card_le_of_injective (fun (g : MonomialMap F (Fin n)) j => (g.perm j, (g.scalar j : F))) fun g h same =>
      MonomialMap.ext (Equiv.ext fun j => congrArg Prod.fst (congrFun same j))
        (funext fun j => Units.ext (congrArg Prod.snd (congrFun same j)))
  have codes : 2 ^ (k * (n - k)) ≤ Nat.card {C : LinearCode F (Fin n) // dim C = k} := by
    rw [card_submodule_finrank_eq (K := F) (V := Fin n → F) k, Module.finrank_fin_fun]
    exact (Nat.pow_le_pow_left Fintype.one_lt_card _).trans (pow_le_gaussBinom Fintype.one_lt_card le)
  have each (C : LinearCode F (Fin n)) : (randomCode F n k).pr (C = ·) ≤ 1 / 2 ^ (k * (n - k)) := by
    rw [Law.pr_congr _ fun _ => eq_comm, ← Law.mass_def, mass_randomCode le]
    split
    · gcongr
      exact_mod_cast codes
    · positivity
  rw [coincidence, independentCodes, Law.pr_prod]
  refine Law.ex_le_const _ fun C => (Law.pr_exists_le_card_mul_const _ fun g : MonomialMap F (Fin n) => each (g.image C)).trans ?_
  grw [mul_one_div, maps, Nat.cast_pow, Nat.cast_mul]

theorem floor_rate_le (hR : R < 1) (n : ℕ) : ⌊R * n⌋₊ ≤ n := Nat.floor_le_of_le (mul_le_of_le_one_left n.cast_nonneg hR.le)

variable (F) in
theorem coincidence_negligible (pos : 0 < R) (hR : R < 1) (d : ℕ) : ∀ᶠ n : ℕ in atTop, coincidence F n ⌊R * n⌋₊ ≤ 1 / n ^ d := by
  have base : (1 : ℝ) < 2 ^ (R / 2 * (1 - R)) := Real.one_lt_rpow one_lt_two (by positivity)
  filter_upwards [(tendsto_pow_const_div_const_pow_of_one_lt 3 base).eventually (gt_mem_nhds one_pos), eventually_ge_atTop d,
    eventually_ge_atTop (card F), eventually_ge_atTop ⌈2 / R⌉₊] with n cubic exponent field long
  have length : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (Fintype.card_pos.trans_le field)
  rw [Nat.ceil_le, div_le_iff₀ pos] at long
  rw [div_lt_one (by positivity)] at cubic
  have quadratic : R * n / 2 * ((1 - R) * n) ≤ (⌊R * n⌋₊ * (n - ⌊R * n⌋₊) : ℕ) := by
    push_cast [floor_rate_le hR n]
    gcongr <;> linarith [Nat.lt_floor_add_one (R * n), Nat.floor_le (show 0 ≤ R * n by positivity)]
  have codes : ((n : ℝ) ^ 3) ^ n ≤ 2 ^ (⌊R * n⌋₊ * (n - ⌊R * n⌋₊)) :=
    calc ((n : ℝ) ^ 3) ^ n ≤ (((2 : ℝ) ^ (R / 2 * (1 - R))) ^ n) ^ n := by gcongr
      _ = 2 ^ (R * n / 2 * ((1 - R) * n)) := by simp only [← Real.rpow_mul_natCast zero_le_two]; ring_nf
      _ ≤ _ := by grw [quadratic, Real.rpow_natCast]; norm_num
  calc _ ≤ _ := coincidence_le (floor_rate_le hR n)
    _ ≤ (n * n) ^ n / ((n : ℝ) ^ 3) ^ n := by gcongr
    _ = 1 / (n : ℝ) ^ n := by field_simp; ring
    _ ≤ 1 / n ^ d := by gcongr

variable [Bits F] [Faithful F]

theorem Solvable.distinguishable (solvable : Solvable F n k S p) (le : k ≤ n) (hS : 0 ≤ S) :
    Distinguishable F n k (S + (n + card F + len F) ^ 20) (p - coincidence F n k) := by
  obtain ⟨A, size, solves⟩ := solvable
  let M : Machine F := { Query := Unit, oracle := fun _ => true, width := n, faithful := inferInstance }
  have : M.Fits (Fin n) := ⟨(Fintype.card_fin n).le⟩
  have : M.Fits (Fin k) := ⟨(Fintype.card_fin k).trans_le le⟩
  have input : M.Poly (fun x : Input F n k × Matrix (Fin n) (Fin n) F => x) 0 := .id
  obtain ⟨verify, ⟨small⟩, verifies⟩ := ((input.fst.fst.mul input.snd).same_code input.fst.snd).mono (b := 20)
  have accepts {C C' : LinearCode F (Fin n)} (hC : dim C = k) (hC' : dim C' = k) (g : MonomialMap F (Fin n)) :
      verify (present k (C, C'), g.matrix) = true ↔ g.image C = C' := by
    simp only [verifies, present, ← g.image_ofGenerator, (echelon_spec hC).2, (echelon_spec hC').2]
  refine ⟨fun x => verify (x, (A x).matrix), (HasCirc.share (f := fun x => (A x).matrix) size small).mono (Nat.le_floor ?_),
    le_trans (sub_le_sub (solves.trans ?_) ?_) (le_abs_self _)⟩
  · push_cast [Machine.size]
    grw [Nat.floor_le hS]
  · refine (randomCode F n k).ex_mono_support fun C mem => (unif (MonomialMap F (Fin n))).pr_mono fun g => ?_
    exact (accepts (dim_of_mem_randomCode le mem) ((g.dim_image C).trans (dim_of_mem_randomCode le mem)) _).2
  · refine Law.pr_mono_support _ fun pair mem accepted => ?_
    obtain ⟨first, second⟩ := Law.mem_support_prod.1 mem
    exact ⟨_, (accepts (dim_of_mem_randomCode le first) (dim_of_mem_randomCode le second) _).1 accepted⟩

/-- **Corollary 1.3, (c) implies (b).** -/
theorem stronglyHard_of_decisionHard (pos : 0 < R) (hR : R < 1) (hard : DecisionIsHard F R) : SearchIsStronglyHard F R := by
  intro d
  filter_upwards [hard (d + 40 + 1), coincidence_negligible F pos hR (d + 40 + 1), eventually_ge_atTop (card F + len F),
    eventually_ge_atTop 2] with n hard rare long two solvable
  replace two : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.2 two
  replace long : (card F : ℝ) + len F ≤ n := by exact_mod_cast long
  have one : (1 : ℝ) ≤ n := by linarith
  refine hard ((solvable.distinguishable (floor_rate_le hR n) (by positivity)).mono ?_ ?_)
  · calc _ ≤ (n : ℝ) ^ d + ((n : ℝ) ^ 2) ^ 20 := by gcongr; nlinarith only [two, long]
      _ ≤ (n : ℝ) ^ (d + 40) + n ^ (d + 40) := by rw [← pow_mul]; gcongr <;> omega
      _ ≤ (n : ℝ) ^ (d + 40 + 1) := by grw [← mul_two, two, pow_succ _ (d + 40)]
  · have half : 1 / (n : ℝ) ^ (d + 40 + 1) ≤ 1 / n ^ d / 2 := by
      rw [div_div, pow_succ _ (d + 40)]
      gcongr
      omega
    linarith

end SearchToDecision
