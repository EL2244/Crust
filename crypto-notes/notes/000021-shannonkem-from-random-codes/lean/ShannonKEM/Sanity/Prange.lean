import ShannonKEM.BasicScheme.SolverProgram
import ShannonKEM.Statements.Classical
/-!
# Prange's algorithm is a program

It keeps `r - 4` random columns, solves the linear system on them, and accepts a solution that has at most
`t` ones. So the assumption fails at the baseline times the cost of an elimination.
-/
noncomputable section
namespace ShannonKEM.KEM.Sanity
open Classical Finset Basic Solver
variable {D : Dimensions} {N : ℕ}

/-- The vector has the syndrome `s` and at most `t` ones. -/
def LightSolution (H : D.Column → Bits D.Check) (s : Bits D.Check) (z : D.Secret) : Prop :=
  (ones z).card < D.t + 1 ∧ ∀ i, combine z H i = s i

/-- One solution for each set of columns, and the union of the light ones. -/
def prange (sets : Fin N → Finset D.Column) (H : D.Column → Bits D.Check) (s : Bits D.Check) :
    D.Secret := fun j =>
  bit (∃ i, LightSolution H s (solve (· ∈ sets i) H s) ∧ solve (· ∈ sets i) H s j = 1)

theorem prange_cost (hD : D.Admissible) (sets : Fin N → Finset D.Column) {X : Type} {W : Wires X}
    {H : X → D.Column → Bits D.Check} {s : X → Bits D.Check} (hH : HasM W H) (hs : HasV W s) :
    Computable (N * (30 * D.n ^ 3)) W unused fun x => prange sets (H x) (s x) := by
  have sizes := hD.sizes
  have isBit (a : Bit) : a = bit (a = 1) := by rcases bit_cases a with rfl | rfl <;> simp [bit]
  let z i x := solve (· ∈ sets i) (H x) (s x)
  have one (i) : Cost (28 * D.n ^ 3) W
      (both (vec (z i)) (· = fun x => bit (LightSolution (H x) (s x) (z i x)))) := by
    refine ((solve_cost hD hH hs (kept := fun _ j => j ∈ sets i) fun _ => Has.const _).bind
      (m := 0 + ((D.k + D.k) * (0 + D.n * 2) + D.n * 4 +
        Nat.card D.Check * (Nat.card D.Column * 2 + 0 + 1 + 1) + 1)) fun V up new => ?_).le ?_
    · have light : B1 ((D.k + D.k) * (0 + D.n * 2) + D.n * 4) V fun x => (ones (z i x)).card < D.t + 1 :=
        (cnv (L := D.n) (c := 0) (D.k + D.k) (fun j x => z i x (finSumFinEquiv.symm j) = 1) fun j =>
          (hasV new _).c1.congr fun x => isBit _).bind fun V' _ count =>
          (ltv D.n _ (fun _ => D.t + 1) (fun _ => False) V' (hasV count) (fun _ => Has.const _)
            (fun x => ⟨(Counting.cn_le _).trans_lt (lt_of_eq_of_lt (by omega) Nat.lt_two_pow_self),
              lt_of_le_of_lt (by omega) Nat.lt_two_pow_self⟩) (Has.const _)).congr fun x => by
            rw [and_false, or_false, card_filter_eq_card_subtype, Counting.cn,
              Nat.card_congr (finSumFinEquiv.symm.subtypeEquiv (q := (z i x · = 1)) fun _ => Iff.rfl)]
      have solves : B1 _ V fun x => ∀ r, combine (z i x) (H x) r = s x r := B1.all _ fun r =>
        (C1.op (m := 0) (fun a b => bit (a = b)) (C1.dot (fun j => up (hH j r)) (hasV new))
          (up (hs r)).c1).congr fun x => bit_congr (combine_apply (z i x) (H x) r).congr_left.symm
      exact Cost.both (.done new) (light.op And solves)
    · simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
      have rows : (D.k + (D.ℓA + D.c)) * ((D.k + D.k) * 2 + 0 + 1 + 1) ≤ D.n * (3 * D.n) :=
        Nat.mul_le_mul (by omega) (by omega)
      have square : D.n * D.n ≤ D.n ^ 3 := by
        rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by decide)
      have linear : D.n ≤ D.n * D.n := Nat.le_mul_self _
      rw [show D.k + D.k = D.n by omega] at rows ⊢
      nlinarith
  have all := (Cost.all _ one).bind fun V _ new =>
    Cost.vec (W := V) (v := fun x => prange sets (H x) (s x)) fun j => B1.any _ fun i =>
      B1.op And (n := 0) (m := 0) (new _ ⟨i, .inr rfl⟩).c1
        ((new _ ⟨i, .inl ⟨j, rfl⟩⟩).c1.congr fun x => isBit _)
  refine (Computable.gates (c := 0) all (.out fun j => .inl (.inr ⟨j, rfl⟩))).le ?_
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
  have : D.n ≤ D.n ^ 3 := Nat.le_self_pow (by decide) _
  rw [show D.k + D.k = D.n by omega]
  nlinarith [Nat.mul_le_mul_left N this]

/-- If one of the sets holds the errors, the algorithm fails only for 1/8 of the matrices. -/
theorem prange_finds (hD : D.Admissible) (long : 16 * (D.n ^ D.t * 4 ^ D.t) ≤ 2 ^ D.r) {e : D.Secret}
    (weight : (ones e).card = D.t) {sets : Fin N → Finset D.Column} {i : Fin N}
    (hit : ones e ⊆ sets i ∧ (sets i).card = D.r - 4) :
    7 / 8 ≤ (unif _).pr fun H => prange sets H (combine e H) = e := by
  have sizes := hD.sizes
  have columns : Fintype.card D.Column = D.n := by simp; omega
  have rows : Fintype.card D.Check = D.r := by simp [add_assoc]
  have dependent : ((unif (D.Column → Bits D.Check)).pr fun H => ¬ Independent H (· ∈ sets i)) ≤ 1 / 16 := by
    refine (pr_dependent _).trans_eq ?_
    rw [hit.2, rows, show D.r = D.r - 4 + 4 by have := hD.rows.1; omega, Nat.add_sub_cancel, pow_add]
    field_simp
    norm_num
  have ambiguous : ((unif (D.Column → Bits D.Check)).pr fun H =>
      ∃ T ∈ powersetCard D.t univ, ¬ Independent H (· ∈ T ∪ ones e)) ≤ 1 / 16 := by
    refine (Law.pr_exists_mem_le_card_mul _ _ (p := 4 ^ D.t / 2 ^ D.r) fun T hT =>
      (pr_dependent _).trans ?_).trans ?_
    · rw [rows, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
      refine div_le_div_of_nonneg_right (pow_le_pow_right₀ one_le_two ?_) (by positivity)
      have := card_union_le T (ones e)
      have := (mem_powersetCard.1 hT).2
      omega
    · rw [card_powersetCard, card_univ, columns, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast (by nlinarith [Nat.mul_le_mul_right (4 ^ D.t) (Nat.choose_le_pow D.n D.t)] :
        D.n.choose D.t * 4 ^ D.t * 16 ≤ 1 * 2 ^ D.r)
  have fails := ((unif _).pr_mono (E := fun H => ¬ prange sets H (combine e H) = e) fun H wrong => ?_).trans
    (((unif _).pr_or_le _ _).trans (add_le_add dependent ambiguous))
  · rw [Law.pr_not] at fails
    linarith
  by_contra good
  obtain ⟨independent, unique⟩ := not_or.1 good
  have found := solve_eq (e := e) (fun j hj => hit.1 (mem_filter.2 ⟨mem_univ _, hj⟩)) (not_not.1 independent)
  have only (z) (fits : LightSolution H (combine e H) z) : z = e := by
    obtain ⟨T, sub, -, size⟩ := exists_subsuperset_card_eq (n := D.t) (subset_univ (ones z))
      (Nat.le_of_lt_succ fits.1) (by rw [card_univ, columns]; omega)
    have := not_not.1 (fun h => unique ⟨T, mem_powersetCard.2 ⟨subset_univ _, size⟩, h⟩) (z + e)
      (fun j hj => mem_union.2 (((by decide : ∀ a b : Bit, a + b = 1 → a = 1 ∨ b = 1) _ _ hj).imp
        (fun h => sub (mem_filter.2 ⟨mem_univ _, h⟩)) fun h => mem_filter.2 ⟨mem_univ _, h⟩))
      (by rw [combine_add, funext fits.2, ZModModule.add_self])
    exact funext fun j => (by decide : ∀ a b : Bit, a + b = 0 → a = b) _ _ (congrFun this j)
  refine wrong (funext fun j => (by decide : ∀ a b : Bit, (a = 1 ↔ b = 1) → a = b) _ _ (bit_one.trans
    ⟨fun ⟨_, fits, h⟩ => only _ fits ▸ h, fun h => ⟨i, ?_⟩⟩))
  rw [found]
  exact ⟨⟨weight.trans_lt (Nat.lt_succ_self _), fun _ => rfl⟩, h⟩

theorem prange_decodes (hD : D.Admissible) (long : 16 * (D.n ^ D.t * 4 ^ D.t) ≤ 2 ^ D.r)
    (tries : 2 * D.n.descFactorial D.t ≤ N * (D.r - 4).descFactorial D.t) {W : ℝ}
    (cheap : ((N * (30 * D.n ^ 3) + 2 : ℕ) : ℝ) ≤ W) : ¬ SD.IsHard ⟨D.n, D.r, D.t⟩ W := by
  have sizes := hD.sizes
  have columns : Fintype.card D.Column = D.n := by simp; omega
  have some : ((univ : Finset D.Column).powersetCard (D.r - 4)).Nonempty :=
    powersetCard_nonempty.2 (by rw [card_univ, columns]; have := hD.rows.2; omega)
  refine not_hard hD ((unifOn _ some).iid (Fin N)) (solver := prange)
    (fun ω _ _ _ _ hH hs => prange_cost hD ω hH hs) cheap fun e weight => ?_
  let Hit (S : Finset D.Column) := ones e ⊆ S ∧ S.card = D.r - 4
  let q := (unifOn _ some).pr Hit
  have rate : 2 ≤ N * q := by
    have : q = (D.r - 4).choose D.t / D.n.choose D.t := by
      rw [← weight, ← columns, ← card_univ, ← pr_powersetCard_superset some (subset_univ _)]
      exact Law.pr_congr_support _ fun S hS =>
        and_iff_left (mem_powersetCard.1 (support_unifOn _ some ▸ hS)).2
    simp only [Nat.descFactorial_eq_factorial_mul_choose, mul_left_comm _ D.t.factorial] at tries
    rw [this, ← mul_div_assoc, le_div_iff₀ (Nat.cast_pos.2 (Nat.choose_pos (by omega)))]
    exact_mod_cast Nat.le_of_mul_le_mul_left tries D.t.factorial_pos
  have misses : (((unifOn _ some).iid (Fin N)).pr fun ω => ∀ i, ¬ Hit (ω i)) ≤ 1 / 3 := by
    have q0 : 0 ≤ q := Law.pr_nonneg _ _
    have q1 : q ≤ 1 := Law.pr_le_one _ _
    rw [Law.pr_iid_forall _ fun S => ¬ Hit S, Law.pr_not, Fintype.card_fin]
    have grow : 3 ≤ (1 + q) ^ N := le_trans (by linarith) (one_add_mul_le_pow (by linarith) N)
    have product : (1 - q) ^ N * (1 + q) ^ N ≤ 1 := by
      rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith)
    nlinarith [pow_nonneg (sub_nonneg.2 q1) N]
  simp only [Law.pr_eq ((unifOn _ some).iid (Fin N))]
  rw [Law.ex_comm]
  refine le_trans ?_ (Law.ex_mono _ (φ := fun ω => if ∀ i, ¬ Hit (ω i) then 0 else 7 / 8) fun ω => ?_)
  · rw [Law.ex_ite]
    linarith
  rw [← Law.pr_eq]
  split_ifs with none
  · exact Law.pr_nonneg _ _
  · obtain ⟨i, hit⟩ := not_forall.1 none
    exact prange_finds hD long weight (not_not.1 hit)

/-- The assumption fails at these costs, about 58 to 63 bits above the baselines. -/
theorem prange_refutes_large_costs :
    ¬ classicalLevel1.problem.IsHard (2 ^ 304) ∧ ¬ classicalLevel3.problem.IsHard (2 ^ 391) ∧
      ¬ classicalLevel5.problem.IsHard (2 ^ 489) := by
  have cast {a n : ℕ} (h : a ≤ 2 ^ n) : (a : ℝ) ≤ 2 ^ n := by exact_mod_cast h
  exact ⟨prange_decodes (D := ⟨63744, 248, 84, 78, 216⟩) (N := 2 ^ 248)
      ⟨by decide, by decide, by decide⟩ (by decide +kernel) (by decide +kernel) (cast (by decide +kernel)),
    prange_decodes (D := ⟨108288, 332, 112, 102, 277⟩) (N := 2 ^ 332)
      ⟨by decide, by decide, by decide⟩ (by decide +kernel) (by decide +kernel) (cast (by decide +kernel)),
    prange_decodes (D := ⟨182272, 428, 126, 120, 341⟩) (N := 2 ^ 428)
      ⟨by decide, by decide, by decide⟩ (by decide +kernel) (by decide +kernel) (cast (by decide +kernel))⟩

end ShannonKEM.KEM.Sanity
