import OneWayHelp.Inverter.Stable
import OneWayHelp.Inverter.Honest
import Shared.Probability.Coupling

/-!
# Sampling preimages with the inverter

The proof of Proposition 11.1, for algorithms that obey the ground rules. A randomized algorithm outputs a pair
`(y, k)`. Given `y`, we ask the inverter for a run with that `y`, try again if it refuses, and return the `k` of the
run. Every real preimage is drawn in proportion to its probability, so the only error is that all the tries are refused.
-/

noncomputable section
namespace OneWayHelp
open Function
variable {Y K : Type}

/-- How far `samp y` is from the conditional law of the second component given that the first is `y`, on average. -/
def samplingError (μ : Law (Y × K)) (samp : Y → Law K) : ℝ :=
  statDist μ (μ.bind fun p => (samp p.1).map fun k => (p.1, k))

theorem samplingError_le_add (μ μ' : Law (Y × K)) (samp : Y → Law K) :
    samplingError μ samp ≤ 2 * statDist μ μ' + samplingError μ' samp :=
  have near := close_statDist μ μ'
  ((near.trans (close_statDist _ _)).trans (near.symm.bind_left _)).statDist_le.trans_eq (by rw [samplingError]; ring)

/-! ## Trying several times -/

section
variable [Nonempty K]

/-- The first answer in `r` tries that is not a refusal. -/
def firstAnswer (μ : Law (Option K)) : ℕ → Law K
  | 0 => .pure (Classical.arbitrary K)
  | r + 1 => μ.bind fun o => o.elim (firstAnswer μ r) .pure

theorem statDist_firstAnswer_le (μ μ' : Law (Option K)) (r : ℕ) :
    statDist (firstAnswer μ r) (firstAnswer μ' r) ≤ r * statDist μ μ' := by
  induction r with
  | zero => simp [firstAnswer, statDist_self]
  | succ r ih =>
    have near := statDist_le_iff.1 ih
    refine ((close_statDist μ μ').bind_bind (δ := r * statDist μ μ') ?_).statDist_le.trans_eq (by push_cast; ring)
    rintro (_ | k)
    · exact near
    · exact .of_eq rfl near.nonneg

theorem le_mass_firstAnswer (μ : Law (Option K)) (k : K) (r : ℕ) :
    μ.mass (some k) * (1 - μ.mass none ^ r) ≤ (1 - μ.mass none) * (firstAnswer μ r).mass k := by
  classical
  induction r with
  | zero => simpa using mul_nonneg (sub_nonneg.2 (μ.mass_le_one none)) ((firstAnswer μ 0).mass_nonneg k)
  | succ r ih =>
    have step : (firstAnswer μ (r + 1)).mass k = μ.mass none * (firstAnswer μ r).mass k + μ.mass (some k) := by
      rw [firstAnswer, Law.mass_bind, μ.mass_def, μ.mass_def, μ.pr_eq, μ.pr_eq, ← Law.ex_mul_const, ← Law.ex_add]
      exact Law.ex_congr _ (by rintro (_ | k') <;> simp [Law.mass_pure])
    rw [step, pow_succ]
    linarith [mul_le_mul_of_nonneg_left ih (μ.mass_nonneg none)]

end

/-! ## The query for a preimage of `y` -/

variable {ι : Type} {κ : ι → Param}

/-- A computation that obeys the ground rules. It leaves a record in each large session, and runs in the same way
wherever those records are available. -/
structure Recorded (κ : ι → Param) (α : Type) where
  record : Sessions κ → ∀ σ, Record (κ σ)
  output : Sessions κ → α
  available : ∀ D σ, record D σ ∈ (D σ).records
  determined : ∀ D D' : Sessions κ, (∀ σ, record D σ ∈ (D' σ).records) → record D' = record D ∧ output D' = output D

namespace Recorded
variable [Fintype ι] (A : Law (Recorded κ (Y × K)))

/-- A conceivable run: the coins of the computation, and records that it could leave. -/
def Ticket : Type := Σ f : A.support, Set.range f.val.record

instance (f : Recorded κ (Y × K)) : Fintype (Set.range f.record) := (Set.finite_range f.record).fintype

instance : Fintype (Ticket A) := inferInstanceAs (Fintype (Σ f : A.support, Set.range f.val.record))

variable {A} in
/-- The output of that run. -/
def Ticket.output (t : Ticket A) : Y × K := t.1.val.output (Set.mem_range.1 t.2.2).choose

open Classical in
/-- The query for a run whose output begins with `y`. Each run is weighted by the probability of its coins. -/
def tickets (y : Y) : Tickets (fun σ => Record (κ σ)) (Ticket A) where
  weight t := if t.output.1 = y then A.mass t.1.val else 0
  weight_nonneg t := by split_ifs <;> simp [A.mass_nonneg]
  record t := t.2.val

/-- The law of the output. -/
def outputs (D : Sessions κ) : Law (Y × K) := A.map fun f => f.output D

/-- For each choice of coins exactly one ticket is valid, that of the real run. -/
theorem total_valid (D : Sessions κ) (y : Y) (P : K → Prop) :
    ((tickets A y).total fun t => (tickets A y).Valid D.state t ∧ P t.output.2) =
      (outputs A D).pr fun p => p.1 = y ∧ P p.2 := by
  classical
  rw [outputs, Law.pr_map, Law.pr_eq, Law.ex_eq_sum_support, ← Finset.sum_coe_sort]
  refine (Fintype.sum_sigma (ι := A.support) _).trans (Finset.sum_congr rfl fun f _ => ?_)
  let own : Ticket A := ⟨f, f.val.record D, D, rfl⟩
  refine (Finset.sum_eq_single own.2 (fun c _ ne => ite_eq_right fun h => ne ?_) (absurd (Finset.mem_univ _))).trans ?_
  · obtain ⟨_, D', rfl⟩ := c
    exact Subtype.ext (f.val.determined D' D h.1).1.symm
  · have valid : (tickets A y).Valid D.state own := f.val.available D
    have same : own.output = f.val.output D := (f.val.determined _ D fun σ =>
      (congrFun (Set.mem_range.1 own.2.2).choose_spec σ).symm ▸ f.val.available D σ).2.symm
    have weight : (tickets A y).weight own = if own.output.1 = y then A.mass f.val else 0 := by congr
    rw [← same]
    by_cases h : P own.output.2
    · exact (ite_eq_left ⟨valid, h⟩).trans (weight.trans (by simp [h]))
    · exact (ite_eq_right fun h' => h h'.2).trans (by simp [h])

theorem count_tickets (D : Sessions κ) (y : Y) : (tickets A y).count D.state = ((outputs A D).map Prod.fst).mass y := by
  simpa only [and_true, Tickets.count, Law.mass_map] using total_valid A D y fun _ => True

/-! ## The sampler -/

variable [DecidableEq ι]

/-- One try. -/
def tryOnce (D : Sessions κ) (y : Y) : Law (Option K) := (invert (tickets A y) D).map (Option.map fun t => t.output.2)

theorem mass_tryOnce_none (D : Sessions κ) (y : Y) :
    (tryOnce A D y).mass none = 1 - (tickets A y).count D.state / hat (tickets A y) D := by
  rw [tryOnce, Law.mass_map, ← mass_invert_none]
  exact Law.pr_congr _ fun _ => Option.map_eq_none_iff

theorem mass_tryOnce_some (D : Sessions κ) (y : Y) (k : K) :
    (tryOnce A D y).mass (some k) = (outputs A D).mass (y, k) / hat (tickets A y) D := by
  classical
  have total : (outputs A D).mass (y, k) = _ :=
    (Law.pr_congr _ fun _ => Prod.ext_iff).trans (total_valid A D y (· = k)).symm
  rw [total, tryOnce, Law.mass_map, Law.pr_eq, Law.ex_eq_sum_mass, Fintype.sum_option, Tickets.total, Finset.sum_div,
    ite_eq_right (by simp), mul_zero, zero_add]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [mass_invert_some]
  by_cases h : t.output.2 = k <;> simp [h]

variable [Nonempty K]

/-- The paper's `Samp`, with `r` tries. -/
def sample (r : ℕ) (D : Sessions κ) (y : Y) : Law K := firstAnswer (tryOnce A D y) r

theorem sample_stable (r : ℕ) (D : Sessions κ) (y : Y) (σ : ι) (act : Action (κ σ)) (fresh : (D σ).Lacks act.1) :
    ((unif (Outcome (κ σ))).ex fun o => statDist (sample A r D y) (sample A r (update D σ ((D σ).replace act o)) y)) ≤
      r * (200 / 2 ^ (κ σ).val) := by
  grw [← invert_stable (tickets A y) D σ act fresh, ← Law.ex_const_mul]
  refine Law.ex_mono _ fun o => (statDist_firstAnswer_le ..).trans ?_
  gcongr
  exact statDist_map_le ..

/-- The sampler is right unless more than three quarters of the hat are blanks, or it is very unlucky. -/
theorem samplingError_le (r : ℕ) (D : Sessions κ) : samplingError (outputs A D) (sample A r D) ≤
    (3 / 4) ^ r + (outputs A D).pr fun p => 4 * (tickets A p.1).count D.state < hat (tickets A p.1) D := by
  classical
  rw [← (outputs A D).ex_const ((3 / 4) ^ r)]
  refine (close_of_mass_ratio_ex (fun _ => by positivity) fun ⟨y, k⟩ possible small => ?_).symm.statDist_le
  have drawn : ((outputs A D).bind fun p => (sample A r D p.1).map fun k => (p.1, k)).mass (y, k) =
      (tickets A y).count D.state * (sample A r D y).mass k := by
    rw [Law.mass_bind, count_tickets, Law.mass_map, Law.pr_eq, ← Law.ex_mul_const]
    refine Law.ex_congr _ fun p => ?_
    rw [Law.mass_map]
    by_cases h : p.1 = y
    · rw [ite_eq_left h, h, one_mul]
      exact Law.pr_congr _ fun _ => by simp
    · rw [ite_eq_right h, zero_mul]
      exact Law.pr_eq_zero _ fun _ e => h (Prod.ext_iff.1 e).1
  have le := count_le_hat (tickets A y) D
  have pos : 0 < hat (tickets A y) D := le.trans_lt' <|
    (Law.mass_pos (Law.mem_support_map.2 ⟨_, possible, rfl⟩)).trans_eq (count_tickets A D y).symm
  have refusal : (tryOnce A D y).mass none ^ r ≤ (3 / 4) ^ r := pow_le_pow_left₀ (Law.mass_nonneg ..) (by
    have : 1 / 4 ≤ (tickets A y).count D.state / hat (tickets A y) D :=
      (le_div_iff₀ pos).2 (by linarith [not_lt.1 small])
    rw [mass_tryOnce_none]
    linarith) r
  have tries := le_mass_firstAnswer (tryOnce A D y) k r
  generalize (tryOnce A D y).mass none ^ r = b at refusal tries
  rw [mass_tryOnce_some, mass_tryOnce_none, sub_sub_cancel, div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_le_div_iff_of_pos_right pos] at tries
  rw [drawn, sample]
  linarith [mul_le_mul_of_nonneg_left refusal ((outputs A D).mass_nonneg (y, k))]

/-- **On average over the sessions, the sampler is almost exact.** -/
theorem ex_samplingError_le (r : ℕ) {ε : ℝ} (few : ∑ σ, (1 / 2 ^ (4 * (κ σ).val) : ℝ) ≤ ε) (small : ε ≤ 1 / 4) :
    ((unif (Sessions κ)).ex fun D => samplingError (outputs A D) (sample A r D)) ≤ (3 / 4) ^ r + ε := by
  -- Only finitely many values of `y` can occur.
  let Ys := ((unif (Sessions κ)).bind fun D => (outputs A D).map Prod.fst).support
  have within (D : Sessions κ) : ((outputs A D).map Prod.fst).support ⊆ Ys :=
    fun y h => Law.mem_support_bind.2 ⟨D, mem_support_unif D, h⟩
  have split (D : Sessions κ) : ((outputs A D).pr fun p => 4 * (tickets A p.1).count D.state < hat (tickets A p.1) D) =
      ∑ y ∈ Ys, if 4 * (tickets A y).count D.state < hat (tickets A y) D then (tickets A y).count D.state else 0 := by
    rw [← Law.pr_map _ Prod.fst fun y => 4 * (tickets A y).count D.state < hat (tickets A y) D, Law.pr_eq,
      Law.ex_eq_sum_of_subset _ (within D)]
    simp only [← count_tickets, mul_ite, mul_one, mul_zero]
  refine (Law.ex_mono _ (samplingError_le A r)).trans ?_
  rw [Law.ex_add, Law.ex_const, Law.ex_congr _ split, Law.ex_sum]
  refine add_le_add le_rfl ((Finset.sum_le_sum fun y _ => hat_rarely_large (tickets A y) few small).trans_eq ?_)
  rw [← Finset.mul_sum, ← Law.ex_sum]
  simp only [count_tickets, Law.sum_mass_of_subset _ (within _), Law.ex_const, mul_one]

end Recorded
end OneWayHelp
