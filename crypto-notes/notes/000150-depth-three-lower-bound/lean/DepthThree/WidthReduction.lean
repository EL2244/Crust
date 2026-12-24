import DepthThree.Correlation
import DepthThree.Statements
import Shared.Complexity.Boolean.Switching
import Shared.LinearAlgebra.Estimates
import Shared.Probability.Concentration.Binomial

/-!
# Subtracting the wide clauses (Section 7)

On a subcube, delete the clauses that are still wide, and subtract the inputs that are now wrongly accepted, sorted by
their first false clause. Each correction is an object of the same kind, on a smaller subcube: a narrow CNF together
with an initial segment of the clauses.

The paper expands this recursion into chains and sums a geometric series. Here it is used once. If `M` is the largest
correlation with such an object, averaged over the random subcube, and `μ` is the same for narrow CNFs alone, then
`M ≤ μ + M / 2`, and so `M ≤ 2 μ`. The number of clauses never appears, because a subcube is charged to at most one
clause (`Charged.unique`).
-/

noncomputable section

namespace DepthThree

open Complexity ProofSystems Finset Real

variable {ι : Type} [Fintype ι] [DecidableEq ι] {j k n : ℕ} {p : ℝ}

/-! ## The cost of having had a wide clause -/

omit [Fintype ι] [DecidableEq ι] in
/-- The sum `γ` of the paper is at most `1/2`. -/
theorem sum_wide_le_half {V : Finset ι} {q : ℝ} (hq : 0 ≤ q) (hj : 2 * exp 1 * #V * q ≤ j + 1) :
    ∑ S ∈ V.powerset, (if j < #S then q ^ #S else 0) ≤ 1 / 2 := by
  have one : 1 ≤ 2 * exp 1 := by linarith [add_one_le_exp 1]
  calc _ ≤ ∑ S ∈ V.powerset, (2 * exp 1 * q) ^ #S / (2 * exp 1) ^ (j + 1) := sum_le_sum fun S _ => by
        split_ifs with wide
        · rw [le_div_iff₀' (by positivity), mul_pow _ q]
          grw [pow_le_pow_right₀ one (show j + 1 ≤ #S from wide)]
        · positivity
    _ = (1 + 2 * exp 1 * q) ^ #V / (2 * exp 1) ^ (j + 1) := by
        rw [← sum_div, add_comm 1, ← sum_pow_mul_eq_add_pow]
        simp only [one_pow, mul_one]
    _ ≤ exp 1 ^ (j + 1) / (2 * exp 1) ^ (j + 1) := by
        gcongr ?_ / _
        refine (one_add_pow_le_exp_mul (by linarith [show 0 ≤ 2 * exp 1 * q by positivity]) _).trans ?_
        rw [← exp_nat_mul]
        exact exp_le_exp.2 (by push_cast; linarith)
    _ = (1 / 2) ^ (j + 1) := by rw [← div_pow, div_mul_cancel_right₀ (exp_ne_zero 1), one_div]
    _ ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num) j.succ_ne_zero

/-- Fixing the variables `V` of a clause, whenever more than `j` of them are free, gives each set of free variables at
most half the weight that it has anyway. -/
theorem ex_wide_le_half (h0 : 0 ≤ p) (h1 : p < 1) {V : Finset ι} (hj : 2 * exp 1 * #V * (p / (1 - p)) ≤ j + 1)
    {φ : Finset ι → ℝ} (hφ : ∀ P, 0 ≤ φ P) :
    ((randomSubset ι p).ex fun P => if j < #(P ∩ V) then φ (P \ V) else 0) ≤ 1 / 2 * (randomSubset ι p).ex φ := by
  have pos := sub_pos.2 h1
  have odds : 0 ≤ p / (1 - p) := by positivity
  let term (t : Finset ι × Finset ι) : ℝ :=
    (if j < #t.1 then (p / (1 - p)) ^ #t.1 else 0) * ((randomSubset ι p).mass t.2 * φ t.2)
  have mass (P : Finset ι) :
      (randomSubset ι p).mass P = (p / (1 - p)) ^ #(P ∩ V) * (randomSubset ι p).mass (P \ V) := by
    have split := card_sdiff_add_card_inter P V
    have := card_le_univ P
    rw [mass_randomSubset h0 h1.le, mass_randomSubset h0 h1.le,
      show Fintype.card ι - #(P \ V) = Fintype.card ι - #P + #(P ∩ V) by omega, pow_add, div_pow,
      div_mul_eq_mul_div, eq_div_iff (pow_pos pos _).ne', ← split]
    ring
  calc _ = ∑ t ∈ univ.image fun P : Finset ι => (P ∩ V, P \ V), term t := by
        rw [Law.ex_eq_sum_mass, sum_image fun P _ Q _ h => by
          rw [← sdiff_union_inter P V, (Prod.mk.inj h).1, (Prod.mk.inj h).2, sdiff_union_inter]]
        refine sum_congr rfl fun P _ => ?_
        rw [mass P]
        dsimp only [term]
        split_ifs <;> ring
    _ ≤ ∑ t ∈ V.powerset ×ˢ univ, term t :=
        sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 fun P _ => by simp) fun t _ _ =>
          mul_nonneg (by positivity) (mul_nonneg (Law.mass_nonneg _ _) (hφ _))
    _ = (∑ S ∈ V.powerset, if j < #S then (p / (1 - p)) ^ #S else 0) * (randomSubset ι p).ex φ := by
        rw [sum_product, Law.ex_eq_sum_mass, sum_mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_right (sum_wide_le_half odds hj) (Law.ex_nonneg _ _ hφ)

/-! ## One round of corrections -/

section Round

variable (C : Fin n → (ι → Bool) → Prop) (j) (g : (ι → Bool) → ℝ)

/-- The clauses before the `i`-th are true at `x`. -/
def Before (i : ℕ) (x : ι → Bool) : Prop := ∀ l : Fin n, l.val < i → C l x

/-- The subcube `(P, x)` is charged to the clause `l`: this clause is false throughout the subcube, and at some point of
it is the first false clause. -/
def Charged (l : Fin n) (P : Finset ι) (x : ι → Bool) : Prop :=
  (∀ y, ¬C l (P.piecewise y x)) ∧ ∃ y, Before C l (P.piecewise y x)

/-- The largest correlation of `g`, on the subcube `(P, x)`, with the conjunction of a CNF of width `j` and an initial
segment of the clauses. -/
def segmentCorrelation (P : Finset ι) (x : ι → Bool) : ℝ :=
  ⨆ t : {N : (ι → Bool) → Prop // Narrow j N} × ℕ,
    correlation (fun y => g (P.piecewise y x)) fun y => t.1.1 y ∧ Before C t.2 (P.piecewise y x)

open Classical in
/-- What the subcube `(P, x)` can contribute to a correction for the clause `l`. -/
def charge (l : Fin n) (P : Finset ι) (x : ι → Bool) : ℝ :=
  if Charged C l P x then segmentCorrelation j C g P x else 0

variable {C j g} {N : (ι → Bool) → Prop} {P : Finset ι} {x : ι → Bool} {V : Fin n → Finset ι}

theorem le_segmentCorrelation (hN : Narrow j N) (i : ℕ) :
    (correlation (fun y => g (P.piecewise y x)) fun y => N y ∧ Before C i (P.piecewise y x)) ≤
      segmentCorrelation j C g P x :=
  le_ciSup (bddAbove_correlation _ fun (t : {N : (ι → Bool) → Prop // Narrow j N} × ℕ) y =>
    t.1.1 y ∧ Before C t.2 (P.piecewise y x)) (⟨N, hN⟩, i)

theorem segmentCorrelation_nonneg : 0 ≤ segmentCorrelation j C g P x :=
  (abs_nonneg _).trans (le_segmentCorrelation (.const True) 0)

theorem charge_nonneg (l : Fin n) : 0 ≤ charge j C g l P x := by
  unfold charge
  split_ifs
  exacts [segmentCorrelation_nonneg, le_rfl]

omit [Fintype ι] in
/-- **A subcube belongs to just one clause.** -/
theorem Charged.unique {l l' : Fin n} (h : Charged C l P x) (h' : Charged C l' P x) : l = l' := by
  obtain ⟨fails, y, before⟩ := h
  obtain ⟨fails', y', before'⟩ := h'
  exact Fin.ext (le_antisymm (not_lt.1 fun lt => fails' y (before l' lt)) (not_lt.1 fun lt => fails y' (before' l lt)))

theorem sum_charge_le : ∑ l, charge j C g l P x ≤ segmentCorrelation j C g P x := by
  unfold charge
  by_cases h : ∃ l, Charged C l P x
  · obtain ⟨l, hl⟩ := h
    rw [sum_eq_single l (fun l' _ ne => ite_eq_right fun hl' => ne (hl'.unique hl)) (by simp), ite_eq_left hl]
  · rw [sum_eq_zero fun l _ => ite_eq_right fun hl => h ⟨l, hl⟩]
    exact segmentCorrelation_nonneg

omit [Fintype ι] [DecidableEq ι] in
open Classical in
/-- **Identity (7.3).** If the clauses outside `W` are true, then either all are true or just one clause of `W` is the
first false one. -/
theorem sort_by_first_false {i : ℕ} {W : Finset (Fin n)} (early : ∀ l ∈ W, l.val < i)
    (rest : ∀ l : Fin n, l.val < i → l ∉ W → C l x) (c : ℝ) :
    (if Before C i x then c else 0) = c - ∑ l ∈ W, if ¬C l x ∧ Before C l x then c else 0 := by
  split_ifs with h
  · rw [sum_eq_zero fun l hl => ite_eq_right fun first => first.1 (h l (early l hl)), sub_zero]
  · obtain ⟨l₀, lt, fails₀⟩ := not_forall₂.1 h
    obtain ⟨l, least⟩ := exists_minimal_of_wellFoundedLT (¬C · x) ⟨l₀, fails₀⟩
    have mem : l ∈ W := by_contra fun out => least.prop (rest l (Nat.lt_of_le_of_lt (least.le fails₀) lt) out)
    rw [sum_eq_single_of_mem l mem, ite_eq_left ⟨least.prop, fun l' lt => not_not.1 (least.not_prop_of_lt lt)⟩, sub_self]
    exact fun l' _ ne => ite_eq_right fun first => least.prop (first.2 l ((least.le first.1).lt_of_ne' ne))

variable (reads : ∀ l, DependsOn (C l) (V l))
include reads

/-- The inputs whose first false clause is `l` lie in a smaller subcube, which is charged to `l`. -/
theorem correction_le (hN : Narrow j N) (l : Fin n) :
    (correlation (fun y => g (P.piecewise y x)) fun y => N y ∧ ¬C l (P.piecewise y x) ∧ Before C l (P.piecewise y x)) ≤
      (unif (ι → Bool)).ex fun y => charge j C g l (P \ V l) (P.piecewise y x) := by
  refine (correlation_le_ex (unif_eq_bind_piecewise (P \ V l)) _ _).trans (Law.ex_mono _ fun y => ?_)
  have nested (z) : P.piecewise ((P \ V l).piecewise z y) x = (P \ V l).piecewise z (P.piecewise y x) := by
    funext i
    by_cases h : i ∈ P <;> simp [piecewise, h]
  simp only [nested, charge]
  split_ifs with charged
  · refine le_trans (correlation_congr fun z => ?_).le
      (le_segmentCorrelation (hN.comp (hasDecisionTree_piecewise (P \ V l) y)) l)
    simp only [charged.1 z, not_false_eq_true, true_and]
  · rw [correlation_congr (T := fun _ => False) fun z => iff_false_intro fun ⟨_, fails, before⟩ =>
      charged ⟨fun z' holds => fails ((reads l fun i (hi : i ∈ V l) => by simp [hi]).mp holds), z, before⟩]
    simp [correlation]

/-- Keep the narrow clauses, and correct for each wide one. -/
theorem segmentCorrelation_le : segmentCorrelation j C g P x ≤ (cnfCorrelation j fun y => g (P.piecewise y x)) +
    ∑ l ∈ {l | j < #(P ∩ V l)}, (unif (ι → Bool)).ex fun y => charge j C g l (P \ V l) (P.piecewise y x) := by
  classical
  have : Nonempty {N : (ι → Bool) → Prop // Narrow j N} := ⟨⟨_, .const True⟩⟩
  refine ciSup_le fun ⟨⟨N, hN⟩, i⟩ => ?_
  let W : Finset (Fin n) := {l | l.val < i ∧ j < #(P ∩ V l)}
  let kept (y : ι → Bool) := N y ∧ ∀ l : Fin n, l.val < i → l ∉ W → C l (P.piecewise y x)
  have narrow : Narrow j kept := hN.and <| .all fun l => .all fun lt => .all fun out =>
    .of_dependsOn (I := P ∩ V l) (by simpa [W, lt] using out) fun y z same => reads l fun v hv => by
      by_cases h : v ∈ P
      exacts [by simpa [h] using same v (mem_inter.2 ⟨h, hv⟩), by simp [h]]
  have identity (y) : (if N y ∧ Before C i (P.piecewise y x) then g (P.piecewise y x) else 0) =
      (if kept y then g (P.piecewise y x) else 0) -
        ∑ l ∈ W, if kept y ∧ ¬C l (P.piecewise y x) ∧ Before C l (P.piecewise y x) then g (P.piecewise y x) else 0 := by
    by_cases h : kept y
    · simpa only [h, h.1, true_and, ite_true] using
        sort_by_first_false (W := W) (fun l hl => (mem_filter.1 hl).2.1) h.2 (g (P.piecewise y x))
    · rw [ite_eq_right fun all => h ⟨all.1, fun l lt _ => all.2 l lt⟩]
      simp only [h, false_and, ite_false, sum_const_zero, sub_zero]
  dsimp only
  rw [correlation_eq, Law.ex_congr _ identity, Law.ex_sub, Law.ex_sum]
  refine (abs_sub _ _).trans (add_le_add ((correlation_eq _ _).ge.trans (narrow.correlation_le _)) ?_)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun l _ =>
    (correlation_eq _ _).ge.trans (correction_le reads narrow l)).trans ?_)
  exact sum_le_sum_of_subset_of_nonneg (fun l hl => mem_filter.2 ⟨mem_univ l, (mem_filter.1 hl).2.2⟩)
    fun l _ _ => Law.ex_nonneg _ _ fun _ => charge_nonneg l

/-- **Each round weighs half as much as the last.** -/
theorem ex_segmentCorrelation_le (h0 : 0 ≤ p) (h1 : p < 1) (hj : ∀ l, 2 * exp 1 * #(V l) * (p / (1 - p)) ≤ j + 1) :
    ((randomSubset ι p).ex fun P => (unif (ι → Bool)).ex (segmentCorrelation j C g P)) ≤
      ((randomSubset ι p).ex fun P => (unif (ι → Bool)).ex fun x => cnfCorrelation j fun y => g (P.piecewise y x)) +
        1 / 2 * (randomSubset ι p).ex fun P => (unif (ι → Bool)).ex (segmentCorrelation j C g P) := by
  refine (Law.ex_mono _ fun P => Law.ex_mono _ fun x => segmentCorrelation_le reads).trans ?_
  simp only [Law.ex_add, Law.ex_sum, ex_piecewise, add_le_add_iff_left]
  calc _ = ∑ l, (randomSubset ι p).ex fun P =>
          if j < #(P ∩ V l) then (unif (ι → Bool)).ex (charge j C g l (P \ V l)) else 0 := by
        simp only [sum_filter, Law.ex_sum]
    _ ≤ ∑ l, 1 / 2 * (randomSubset ι p).ex fun P => (unif (ι → Bool)).ex (charge j C g l P) :=
        sum_le_sum fun l _ => ex_wide_le_half h0 h1 (hj l) (φ := fun P => (unif (ι → Bool)).ex (charge j C g l P))
          fun P => Law.ex_nonneg _ _ fun _ => charge_nonneg l
    _ = 1 / 2 * (randomSubset ι p).ex fun P => (unif (ι → Bool)).ex fun x => ∑ l, charge j C g l P x := by
        simp only [Law.ex_sum, mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Law.ex_mono _ fun P => Law.ex_mono _ fun x => sum_charge_le) (by norm_num)

end Round

/-! ## The lemma -/

/-- Width reduction, with the restriction given by its free variables `P` and a point `x`. -/
theorem cnfCorrelation_le_two_mul (h0 : 0 ≤ p) (h1 : p < 1) (hj : 2 * exp 1 * k * (p / (1 - p)) ≤ j + 1)
    (g : (ι → Bool) → ℝ) : cnfCorrelation k g ≤
      2 * (randomSubset ι p).ex fun P => (unif (ι → Bool)).ex fun x =>
        cnfCorrelation j fun y => g (P.piecewise y x) := by
  refine cnfCorrelation_le fun S hS => ?_
  obtain ⟨F, width, rfl⟩ := narrow_iff_cnf.1 hS
  let C (l : Fin F.length) := (F.get l).Holds
  choose V small reads using fun l => exists_variables (F.get l)
  have halving := ex_segmentCorrelation_le (C := C) (j := j) (g := g) reads h0 h1 fun l => by
    have := sub_pos.2 h1
    grw [small l, width _ (F.get_mem l), hj]
  have start : correlation g F.Holds ≤
      (randomSubset ι p).ex fun P => (unif (ι → Bool)).ex (segmentCorrelation j C g P) :=
    Law.const_le_ex _ fun P => (correlation_le_ex (unif_eq_bind_piecewise P) g _).trans <| Law.ex_mono _ fun x =>
      le_trans (correlation_congr fun y => ⟨fun h => ⟨trivial, fun l _ => h _ (F.get_mem l)⟩, fun h D hD => by
        obtain ⟨l, rfl⟩ := List.get_of_mem hD
        exact h.2 l l.2⟩).le (le_segmentCorrelation (.const True) F.length)
  linarith

/-- **Lemma 7.1.** -/
theorem width_reduction : WidthReduction := by
  intro m k j p g h0 h1 two hj
  simp only [randomRestriction_eq_bind, Law.ex_bind, Law.ex_map, fill_eq_piecewise]
  exact cnfCorrelation_le_two_mul h0.le h1 (hj.trans (by exact_mod_cast (by omega : j ≤ j - 1 + 1))) g

/-- The way in which the lemma is used: it suffices to defeat the narrow CNFs for all but a few sets of free
variables. -/
theorem cnfCorrelation_le_of_narrow (h0 : 0 ≤ p) (h1 : p < 1) (hj : 2 * exp 1 * k * (p / (1 - p)) ≤ j + 1)
    {Ω : Type} (μ : Law Ω) {g : Ω → (ι → Bool) → ℝ} (hg : ∀ a x, |g a x| ≤ 1) {bad : Finset ι → Prop} {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∀ P, ¬bad P → ∀ x, (μ.ex fun a => cnfCorrelation j fun y => g a (P.piecewise y x)) ≤ ε) :
    (μ.ex fun a => cnfCorrelation k (g a)) ≤ 2 * (ε + (randomSubset ι p).pr bad) := by
  refine (μ.ex_mono fun a => cnfCorrelation_le_two_mul h0 h1 hj (g a)).trans ?_
  rw [Law.ex_const_mul, μ.ex_comm]
  simp only [μ.ex_comm (unif (ι → Bool))]
  exact mul_le_mul_of_nonneg_left (Law.ex_le_add_pr _ hε
    (fun P => Law.ex_le_const _ fun x => μ.ex_le_const fun a => cnfCorrelation_le_one fun y => hg a _)
    fun P good => Law.ex_le_const _ (h P good)) (by norm_num)

end DepthThree
