import WorstCaseCodes.Reduction.PartialDetector
import WorstCaseCodes.Reduction.Trials

/-!
# A failure points at a position (Lemma 3.10, Steps 1 to 3)

Suppose that the solver fails on the short sums of a good practice pair. It works on uniform coefficients, and we can get
there one equation at a time, and within an equation one position at a time. So there are an equation `j` and a position `i`
that the solver can feel. Lemma 3.9 then finds layers `p` and `q` at which the recipe is steady.
-/

noncomputable section
namespace WorstCaseCodes
open Complexity Cryptography Finset Matrix

/-- The hybrid argument over the elements of a set, taken in the order of their keys. -/
private theorem sub_empty_eq_sum {ι κ : Type} [DecidableEq ι] [LinearOrder κ] {key : ι → κ} (inj : Function.Injective key)
    (F : Finset ι → ℝ) (S : Finset ι) :
    F S - F ∅ = ∑ i ∈ S, (F (insert i {j ∈ S | key j < key i}) - F {j ∈ S | key j < key i}) := by
  induction S using Finset.induction_on_max_value key with
  | empty => simp
  | insert a S new last ih =>
    have all : {j ∈ insert a S | key j < key a} = S := by
      rw [filter_insert, ite_eq_right (lt_irrefl _)]
      exact filter_true_of_mem fun j hj => (last j hj).lt_of_ne fun same => new (inj same ▸ hj)
    rw [sum_insert new, all, sum_congr rfl fun i hi => by rw [filter_insert, ite_eq_right (last i hi).not_gt], ← ih]
    ring

variable {h : ℕ} {P : Params h}

namespace Recipe
variable (R : Recipe P) (solver : Solver P.k P.m)

/-- The probability that the test accepts a sum in which the positions `U` have been made uniform. -/
def acceptance (U : Finset (Fin P.n)) : ℝ :=
  (P.sums (P.raise R.trust U)).ex fun v => (R.test solver (P.sumOf R.e v)).pr (· = 1)

/-- How strongly the test feels position `i` once the earlier positions are uniform. This is the paper's `-Δᵢ`. -/
def signal : ℝ := (P.sums (P.raise R.trust R.earlier)).ex fun v => bias (R.probe solver (P.sumOf R.e v))

/-! ## Step 1: an equation -/

theorem acceptance_eq (U : Finset (Fin P.n)) : R.acceptance solver U = P.success solver fun j =>
    P.equation R.e (if j = R.j then P.raise R.trust U else if j < R.j then P.raise R.trust R.skippedᶜ else R.trust) R.ζ := by
  let others (j : Fin P.m) := P.equation R.e (if j < R.j then P.raise R.trust R.skippedᶜ else R.trust) R.ζ
  have draw_last (ν : Law P.Row) (φ : (Fin P.m → P.Row) → ℝ) : (Law.pi fun j => if j = R.j then ν else others j).ex φ =
      ν.ex fun row => (Law.pi others).ex fun rows => φ (Function.update rows R.j row) := by
    simp only [← Function.update_apply others, Law.pi_update, Law.ex_bind, Law.ex_map, Law.ex_comm ν]
  have accepts (s : Str P.k) : (if s = 0 then 1 else 0 : F2) = 1 ↔ s = 0 := by simp
  have split (j : Fin P.m) (t t' : P.Trust) := apply_ite (P.equation R.e · R.ζ) (j = R.j) t t'
  simp only [acceptance, test, Law.pr_map, accepts, Params.success, Params.solve, Law.pr_bind, split]
  simp only [others] at draw_last
  simp only [draw_last]
  rfl

/-- If uniform coefficients help the solver by `m * gap`, then in some equation they help it by `gap` (3.7). -/
theorem exists_equation (m_pos : 0 < P.m) {gap : ℝ}
    (fails : P.m * gap ≤
      P.trialSuccess solver R.e (P.raise R.trust R.skippedᶜ) R.ζ - P.trialSuccess solver R.e R.trust R.ζ) :
    ∃ j, gap ≤ { R with j }.acceptance solver R.skippedᶜ - { R with j }.acceptance solver ∅ := by
  let hybrid (t : ℕ) := P.success solver fun j =>
    P.equation R.e (if j.val < t then P.raise R.trust R.skippedᶜ else R.trust) R.ζ
  obtain ⟨t, ht, step⟩ := exists_le_of_sum_le (s := range P.m) (f := fun _ => gap) (g := fun t => hybrid (t + 1) - hybrid t)
    ⟨0, mem_range.2 m_pos⟩ (by rw [sum_range_sub]; simpa [hybrid, Params.trialSuccess] using fails)
  have nothing : P.raise R.trust ∅ = R.trust := funext fun _ => ite_eq_right (notMem_empty _)
  refine ⟨⟨t, mem_range.1 ht⟩, step.trans_eq (congrArg₂ _ ?_ ?_)⟩ <;>
  · simp only [acceptance_eq, nothing, Fin.ext_iff, Fin.lt_def]
    refine congrArg (P.success solver) (funext fun j => ?_)
    split_ifs <;> first | rfl | omega

/-! ## Step 2: a position -/

/-- Making position `i` uniform adds it to the sum with probability 1/2. -/
theorem acceptance_insert (clean : R.e R.i = 0) :
    R.acceptance solver (insert R.i R.earlier) - R.acceptance solver R.earlier = R.signal solver / 2 := by
  have twice : P.raise R.trust (insert R.i R.earlier) = P.raise (P.raise R.trust R.earlier) {R.i} :=
    funext fun i => by simp only [Params.raise, mem_insert, mem_singleton, ite_or]
  have added (v u : Str P.n) : P.sumOf R.e (v + fun i => if i ∈ ({R.i} : Finset _) then u i else 0) =
      P.sumOf R.e v + (fun a => u R.i * P.G a R.i, 0) := by
    simp only [Params.sumOf, mulVec_add, add_dotProduct, Prod.mk_add_mk]
    congr 2
    · exact funext fun a => by simp [mulVec, dotProduct, mul_comm]
    · simp [dotProduct, clean]
  rw [acceptance, twice, Params.sums_raise, add_ex, acceptance, signal, ← Law.ex_sub, ← Law.ex_div_const]
  refine Law.ex_congr _ fun v => ?_
  simp only [ex_law, added]
  rw [unif_pi fun _ : Fin P.n => F2,
    Law.ex_pi_apply (fun _ => unif F2) R.i fun c => (R.test solver (P.sumOf R.e v + (fun a => c * P.G a R.i, 0))).pr (· = 1)]
  have zero : ((fun a => 0 * P.G a R.i, 0) : P.Row) = 0 := by simp only [zero_mul]; rfl
  simp only [probe, bias_bind, ex_unif_F2, zero, add_zero]
  simp only [bias_eq, Law.pr_map, F2.add_one_eq_one_iff, Law.pr_not]
  ring

/-- If the test notices when all the positions become uniform, then it feels one of them. -/
theorem exists_position (hP : P.InRange) (covers : ∀ i ∉ R.skipped, R.e i = 0)
    (gap : P.n * P.α ≤ R.acceptance solver R.skippedᶜ - R.acceptance solver ∅) :
    ∃ i ∉ R.skipped, R.trust i ≠ Fin.last h ∧ P.α ≤ { R with i }.signal solver := by
  have total : R.acceptance solver R.skippedᶜ - R.acceptance solver ∅ =
      ∑ i ∈ R.skippedᶜ, { R with i }.signal solver / 2 := by
    rw [sub_empty_eq_sum (key := fun i => toLex (R.trust i, i)) (fun _ _ same => congrArg (fun x => (ofLex x).2) same)]
    refine sum_congr rfl fun i hi => ?_
    have earlier : {j ∈ R.skippedᶜ | toLex (R.trust j, j) < toLex (R.trust i, i)} = { R with i }.earlier := by
      ext j
      rw [earlier, mem_filter, mem_filter]
      simp [level, Prod.Lex.lt_iff]
    rw [earlier]
    exact acceptance_insert { R with i } solver (covers i (mem_compl.1 hi))
  obtain ⟨i, hi, felt⟩ : ∃ i ∉ R.skipped, P.α ≤ { R with i }.signal solver := by
    by_contra! faint
    have small := sum_le_card_nsmul R.skippedᶜ (fun i => { R with i }.signal solver / 2) (P.α / 2) fun i hi => by
      linarith [faint i (mem_compl.1 hi)]
    have count : (#R.skippedᶜ : ℝ) ≤ P.n := Nat.cast_le.2 ((card_le_univ _).trans_eq (Fintype.card_fin _))
    rw [nsmul_eq_mul] at small
    linarith [mul_le_mul_of_nonneg_right count hP.α_pos.le, mul_pos (Nat.cast_pos.2 hP.n_pos) hP.α_pos]
  refine ⟨i, hi, fun top => ?_, felt⟩
  -- A position at the top level is uniform from the start, so the test cannot feel it.
  have same (U : Finset (Fin P.n)) : P.raise R.trust (insert i U) = P.raise R.trust U :=
    funext fun j => by by_cases hj : j = i <;> simp [Params.raise, hj, top]
  have step := acceptance_insert { R with i } solver (covers i hi)
  simp only [acceptance, same] at step
  linarith [hP.α_pos]

/-! ## Step 3: two kinds of layers -/

/-- If every position outside the weak spot is already uniform or trusted as much as `i`, then a sum contains `J` layers
inside the weak spot and `J'` layers outside. -/
theorem sums_eq_layers (hP : P.InRange) (strong : ∀ i ∉ R.weak, i ∈ R.earlier ∨ R.level ≤ R.trust i) :
    P.sums (P.raise R.trust R.earlier) = P.J • R.inside + R.J' • R.outside + R.remainder := by
  have restore {l : Fin (h + 1)} {t : ℕ} (le : t ≤ P.layers l) :
      t • bernoulliBit P.η + P.coordinate l t = P.coordinate l 0 := by
    unfold Params.coordinate
    split_ifs
    · rw [add_comm, unif_add]
    · rw [← add_nsmul, Nat.add_sub_cancel' le, Nat.sub_zero]
  simp only [inside, outside, remainder, nsmul_pi, pi_add]
  refine congrArg Law.pi (funext fun i => ?_)
  split_ifs with weak
  · rw [nsmul_zero, add_zero, restore (hP.J_le_layers _)]
  · rw [nsmul_zero, zero_add, J', restore (hP.layers_mono ?_)]
    unfold Params.raise
    split_ifs with uniform
    exacts [Fin.le_last _, (strong i weak).resolve_left uniform]

/-- If the test feels the position, then Lemma 3.9 (a) finds layers at which the recipe is steady. -/
theorem exists_steady (hP : P.InRange) (light : hammingNorm R.e ≤ 2 * P.w) (kept : R.i ∉ R.skipped)
    (low : R.level ≠ Fin.last h) (strong : ∀ i ∉ R.weak, i ∈ R.earlier ∨ R.level ≤ R.trust i) (felt : P.α ≤ R.signal solver) :
    ∃ p q, { R with p, q }.Steady solver 1 := by
  let L := R.layered solver
  have mean : P.α ^ 2 ≤ (L.Z L.J L.J').ex L.D ^ 2 := by
    rw [signal, R.sums_eq_layers hP strong] at felt
    exact pow_le_pow_left₀ hP.α_pos.le felt 2
  have noticeable : 1 < 4 ^ P.Λ * P.α ^ 2 := by
    have lt : P.A ^ 2 < 4 ^ P.Λ := by
      rw [show 4 = 2 ^ 2 from rfl, pow_right_comm]
      exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self one_lt_two _) two_ne_zero
    rw [Params.α, _root_.one_div_pow, mul_one_div, one_lt_div (pow_pos (Nat.cast_pos.2 hP.A_pos) 2)]
    exact_mod_cast lt
  obtain ⟨p, hp, q, hq, inside, outside⟩ := L.exists_steady_step (Λ := P.Λ) (N' := P.N ^ (R.level.val + 1)) (Nat.succ_pos _)
    hP.N_pos (Nat.pow_pos hP.N_pos) (by simp only [L, layered, Params.J]; ring)
    (by simp only [L, layered, J', Params.layers, Params.J]; ring)
    (fun _ => Law.abs_ex_le_const _ fun _ => abs_bias_le_one _)
    (noticeable.trans_le (mul_le_mul_of_nonneg_left mean (by positivity)))
  refine ⟨⟨p, hp⟩, ⟨q, hq.trans_le (hP.layers_mono (Fin.le_last _))⟩,
    ⟨(Params.light_iff _).1 light, kept, low, hq⟩, ?_, ?_, ?_⟩
  · rw [one_mul]
    exact mean.trans (L.sq_mean_le_V hp.le hq.le)
  · rw [one_mul]
    exact inside
  · rw [one_mul, Params.ω, _root_.one_div_pow, ← Nat.cast_pow]
    exact outside

end Recipe

/-! ## The three steps together -/

/-- A failure costs the solver `ε / 2`. That pays for rounding the noise rate, and leaves `α` for each of the `m n` steps. -/
theorem Params.InRange.signal_add_rounding_le (hP : P.InRange) :
    P.m * (P.n * P.α) + P.m / grid P.n P.m P.T ≤ 1 / P.T / 2 := by
  have m_pos : (0 : ℝ) < P.m := Nat.cast_pos.2 hP.m_pos
  have n_pos : (0 : ℝ) < P.n := Nat.cast_pos.2 hP.n_pos
  have T_pos : (0 : ℝ) < P.T := Nat.cast_pos.2 hP.T_pos
  have quarter : P.m * (P.n * P.α) = 1 / P.T / 4 := by simp only [Params.α, Params.A]; push_cast; field_simp
  have rounding : (P.m / grid P.n P.m P.T : ℝ) ≤ 1 / P.T / 8 := by
    have fine : 8 * P.m * P.T ≤ grid P.n P.m P.T :=
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos hP.n_pos)).trans (Nat.le_pow_clog one_lt_two _)
    rw [div_div, div_le_div_iff₀ (Nat.cast_pos.2 P.grid_pos) (by positivity)]
    norm_cast
    linarith
  linarith [one_div_pos.2 T_pos]

namespace State
variable (σ : State P) {solver : Solver P.k P.m} {e Φ : Str P.n} {i : Fin P.n} {l l' : ℕ}

theorem weakSpot_subset (le : l ≤ l') : σ.weakSpot e Φ l ⊆ σ.weakSpot e Φ l' :=
  monotone_nat_of_le_succ (f := σ.weakSpot e Φ) (fun _ _ hi => mem_filter.2 ⟨mem_univ _, .inl hi⟩) le

/-- Outside the weak spot there are neither errors nor flags. -/
theorem cleared_of_notMem (outside : i ∉ σ.weakSpot e Φ l) : e i = 0 ∧ σ.trust Φ i = (σ i).level := by
  obtain ⟨clean, unflagged⟩ : e i ≠ 1 ∧ Φ i ≠ 1 := by simpa [weakSpot] using mt (σ.weakSpot_subset l.zero_le ·) outside
  exact ⟨F2.ne_one_iff.1 clean, ite_eq_right unflagged⟩

/-- A position can enter the weak spot only at its own level. -/
theorem notMem_weakSpot_of_level_lt (outside : i ∉ σ.weakSpot e Φ l) (low : (σ i).level.val < l) (le : l ≤ l') :
    i ∉ σ.weakSpot e Φ l' := by
  induction l', le using Nat.le_induction with
  | base => exact outside
  | succ l' le ih => exact fun hi => (mem_filter.1 hi).2.elim ih fun enters => by omega

/-- A position that is not skipped can store a partial detector with the weak spot of its level. -/
theorem admissible_of_notMem (kept : i ∉ σ.weakSpot e Φ h) (low : (σ i).level.val < h) :
    Admissible P.b (σ i).spots (σ.weakSpot e Φ (σ i).level) :=
  not_not.1 fun refuses => kept (σ.weakSpot_subset low (mem_filter.2 ⟨mem_univ _, .inr ⟨rfl, refuses⟩⟩))

/-- **Lemma 3.10.** On a good pair, either the solver succeeds, or its failure gives a steady candidate. -/
theorem Good.succeeds_or_steady {σ : State P} {C : BinaryCode P.n} {τ d : ℝ} (good : σ.Good τ d e Φ) (hP : P.InRange)
    (presents : Presents P.G P.pad C) (distance : C.DistanceAtLeast d) (half : τ ≤ 1 / 2)
    (solves : 1 / P.T ≤ solveProb τ solver) :
    (∃ ζ, 1 / P.T / 2 ≤ P.trialSuccess solver e (σ.trust Φ) ζ) ∨ ∃ c, (σ.candidate e Φ c).Steady solver 1 := by
  have covers : ∀ i ∉ σ.weakSpot e Φ h, e i = 0 := fun i hi => (σ.cleared_of_notMem hi).1
  obtain ⟨ζ, works⟩ := Params.exists_trialSuccess_raise solver presents distance good.few_skipped covers good.quiet half
  refine (le_or_gt (1 / P.T / 2 : ℝ) (P.trialSuccess solver e (σ.trust Φ) ζ)).imp (⟨ζ, ·⟩) fun fails => ?_
  obtain ⟨-, j₀, i₀, p₀, q₀⟩ := hP.nonempty_choice
  obtain ⟨j, gap⟩ := (σ.candidate e Φ (ζ, j₀, i₀, p₀, q₀)).exists_equation solver hP.m_pos (gap := P.n * P.α)
    (by simp only [candidate]; linarith [hP.signal_add_rounding_le])
  obtain ⟨i, kept, low, felt⟩ := (σ.candidate e Φ (ζ, j, i₀, p₀, q₀)).exists_position solver hP covers gap
  obtain ⟨p, q, steady⟩ := (σ.candidate e Φ (ζ, j, i, p₀, q₀)).exists_steady solver hP good.light kept low
    (fun i' outside => (lt_or_ge _ _).imp_left fun lower : σ.trust Φ i' < σ.trust Φ i =>
      mem_filter.2 ⟨mem_univ _, σ.notMem_weakSpot_of_level_lt outside
        (by rwa [(σ.cleared_of_notMem outside).2, (σ.cleared_of_notMem kept).2] at lower) (Fin.is_le _), .inl lower⟩) felt
  exact ⟨(ζ, j, i, p, q), steady⟩

end State
end WorstCaseCodes
