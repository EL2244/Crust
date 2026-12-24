import MerkleOptimal.Views.Estimates

/-!
# Adapted families

Eve has the whole transcript, but the estimates at time `s` concern an eavesdropper who has seen only the earlier
messages. So in Section 11 she keeps a set of queries `E_s` for every time `s`, chosen without looking at later
messages. This file defines such families and the last time `τ` by which an execution has not failed, and sums the three
estimates over the cells of a family.
-/

noncomputable section
namespace MerkleOptimal.Stepwise
open Finset

variable {Q E C M K : Type} [Fintype Q] [DecidableEq Q] [Fintype E] [DecidableEq E] [Fintype C]
  {O : Oracle Q E} {S : Stepwise O C M K}

/-- An *adapted family* assigns to each execution sets of queries `E_0 ⊆ E_1 ⊆ …`, each of which is constant on its own
cell. -/
structure Family (S : Stepwise O C M K) where
  queries : S.Execution → ℕ → Finset Q
  mono : ∀ e, Monotone (queries e)
  adapted : ∀ e s, ∀ d ∈ (e.cell s (queries e s)).executions, queries d s = queries e s

namespace Family
variable (F : S.Family) (e : S.Execution) {r s : ℕ}

/-- The family with no queries. -/
def empty (S : Stepwise O C M K) : S.Family := ⟨fun _ _ => ∅, fun _ => monotone_const, fun _ _ _ _ => rfl⟩

/-- `C_s`. -/
abbrev cell (s : ℕ) : S.Cell := e.cell s (F.queries e s)

/-- Eve's loss if she guesses from the last cell. -/
def loss : ℝ :=
  (S.law.pr fun e => e.secret .alice = e.secret .bob) - S.law.pr fun e => (F.cell e S.T).guess = e.secret .bob

/-- The cell `C_s` determines the earlier ones. -/
theorem cell_eq {e d : S.Execution} (hd : d ∈ (F.cell e s).executions) (le : r ≤ s) : F.cell d r = F.cell e r := by
  have same := Execution.cell_eq_of_le hd le (F.mono e le)
  rw [cell, F.adapted e r d (same ▸ d.mem_cell _ _), same]

/-- The cells `C_s` partition the executions. -/
theorem ex_le_ex_of_cells (s : ℕ) {f g : S.Execution → ℝ}
    (h : ∀ e₀, ∑ e ∈ (F.cell e₀ s).executions, S.law.mass e * f e ≤
      ∑ e ∈ (F.cell e₀ s).executions, S.law.mass e * g e) : S.law.ex f ≤ S.law.ex g := by
  rw [Law.ex_eq_sum_mass, Law.ex_eq_sum_mass]
  exact sum_le_sum_of_blocks (fun e => (F.cell e s).executions) (fun e _ => e.mem_cell _ _)
    (fun _ _ _ hd => ⟨mem_univ _, congrArg _ (F.cell_eq hd le_rfl)⟩) fun e _ => h e

/-- The event is a union of cells `C_s`. -/
def KnownAt (s : ℕ) (event : S.Execution → Prop) : Prop := ∀ e, ∀ d ∈ (F.cell e s).executions, event d ↔ event e

/-! ## The time of the first failure -/

/-- `S_t`, the overlap accumulated before time `t`. -/
def accumulated (t : ℕ) : ℝ := ∑ s ∈ range t, e.newOverlap s (O.read (F.queries e s) e.table)

/-- The chance that the execution has not failed by time `t`. -/
def alive (t : ℕ) : ℝ := survival (F.accumulated e t)

@[simp] theorem alive_zero : F.alive e 0 = 1 := by simp [alive, accumulated]

theorem overlap_le_accumulated (t : ℕ) : e.overlap t (O.read (F.queries e t) e.table) ≤ F.accumulated e t := by
  induction t with
  | zero => simp [accumulated]
  | succ t ih =>
    have less := e.overlap_anti (t + 1) (O.read_mono (F.mono e (t.le_add_right 1)) e.table)
    rw [accumulated, sum_range_succ, ← accumulated, Execution.newOverlap]
    linarith

theorem alive_sub_alive (t : ℕ) :
    F.alive e t - F.alive e (t + 1) = e.fails t (F.cell e t).known (F.accumulated e t) := by
  rw [alive, alive, accumulated.eq_1 F e (t + 1), sum_range_succ]
  rfl

/-- The law of `τ`, the last time up to `T` by which the execution has not failed. -/
def τ : Law ℕ :=
  .ofFinset (range (S.T + 1)) (fun s => if s < S.T then F.alive e s - F.alive e (s + 1) else F.alive e s)
    (fun s _ => by split_ifs; exacts [F.alive_sub_alive e s ▸ e.fails_nonneg _ _ _, survival_nonneg _])
    (by rw [sum_range_succ, sum_congr rfl fun s hs => ite_eq_left (mem_range.1 hs), sum_range_sub']; simp)

theorem ex_τ (g : ℕ → ℝ) :
    (F.τ e).ex g = ∑ s ∈ range S.T, (F.alive e s - F.alive e (s + 1)) * g s + F.alive e S.T * g S.T := by
  rw [τ, Law.ex_ofFinset, sum_range_succ, ite_eq_right (lt_irrefl _),
    sum_congr rfl fun s hs => by rw [ite_eq_left (mem_range.1 hs)]]

/-- A sum up to `τ` includes the term `s` if the execution has not failed by time `s`. -/
theorem ex_τ_sum (δ : ℕ → ℝ) :
    ((F.τ e).ex fun τ => ∑ s ∈ range (τ + 1), δ s) = ∑ s ∈ range (S.T + 1), F.alive e s * δ s := by
  rw [ex_τ]
  induction S.T with
  | zero => simp
  | succ T ih =>
    rw [sum_range_succ (fun s => F.alive e s * δ s), ← ih, sum_range_succ, sum_range_succ δ (T + 1)]
    ring

/-- If Eve asks more, then the execution fails later. -/
theorem ex_τ_mono {F F' : S.Family} (more : ∀ s, F.queries e s ⊆ F'.queries e s) {g : ℕ → ℝ} (mono : Monotone g) :
    (F.τ e).ex g ≤ (F'.τ e).ex g := by
  have steps : g = fun τ => g 0 + ∑ s ∈ range (τ + 1), (g s - g (s - 1)) :=
    funext fun τ => eq_add_of_sub_eq' (sum_range_sub (fun s => g (s - 1)) (τ + 1)).symm
  rw [steps]
  simp only [Law.ex_add, Law.ex_const, ex_τ_sum]
  refine add_le_add le_rfl (sum_le_sum fun t _ => mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 (mono (t.sub_le 1))))
  exact survival_anti (sum_le_sum fun s _ => e.newOverlap_anti s (O.read_mono (more s) _))

/-- The mean of a function of the execution and `τ`. -/
def mean (g : S.Execution → ℕ → ℝ) : ℝ := S.law.ex fun e => (F.τ e).ex (g e)

theorem mean_mono {f g : S.Execution → ℕ → ℝ} (h : ∀ e, ∀ τ ≤ S.T, f e τ ≤ g e τ) : F.mean f ≤ F.mean g :=
  S.law.ex_mono fun e => Law.ex_mono_support _ fun s possible => h e s <| not_lt.1 fun late =>
    Law.mem_support.1 possible ((Law.mass_ofFinset _ _ _ _ _).trans (ite_eq_right (by simpa using late)))

/-- `Pr[τ < T]`, the probability of a failure. -/
def failure : ℝ := F.mean fun _ τ => 𝟙[τ < S.T]

theorem mean_failed (g : S.Execution → ℕ → ℝ) : (F.mean fun e τ => 𝟙[τ < S.T] * g e τ) =
    ∑ s ∈ range S.T, S.law.ex fun e => (F.alive e s - F.alive e (s + 1)) * g e s := by
  simp only [mean, ex_τ, lt_irrefl, ind_false, zero_mul, mul_zero, add_zero, Law.ex_sum]
  exact sum_congr rfl fun s hs => by simp only [ind_of (mem_range.1 hs), one_mul]

theorem mean_survived (g : S.Execution → ℕ → ℝ) :
    (F.mean fun e τ => 𝟙[τ = S.T] * g e τ) = S.law.ex fun e => F.alive e S.T * g e S.T :=
  S.law.ex_congr fun e => by
    rw [ex_τ, sum_eq_zero fun s hs => by simp [(mem_range.1 hs).ne]]
    simp

/-! ## The three estimates, summed over cells -/

theorem overlap_le (e₀ : S.Execution) (s : ℕ) :
    ∀ e ∈ (F.cell e₀ s).executions, e.overlap (F.cell e₀ s).time (F.cell e₀ s).known ≤ F.accumulated e s :=
  fun e he => F.cell_eq he le_rfl ▸ F.overlap_le_accumulated e s

variable (sandwich : S.Sandwich S.law.mass S.law.mass) {event : S.Execution → Prop}
include sandwich

/-- (Heavy query), on an event that makes the likelihood of `x` at least `p`. -/
theorem heavy_query (known : F.KnownAt s event) (le : s ≤ S.T) {i : Party} {x : Q} {p : ℝ}
    (likely : ∀ e, event e → p ≤ (F.cell e s).likelihood i x) :
    (S.law.ex fun e => F.alive e s * (𝟙[event e] * p)) ≤
      S.law.ex fun e => 𝟙[event e] * 𝟙[x ∈ O.answered (e.knows i S.T)] := by
  refine F.ex_le_ex_of_cells s fun e₀ => ?_
  by_cases happens : event e₀ <;>
    simp +contextual only [known e₀, happens, ind_true, ind_false, one_mul, zero_mul, mul_zero, le_refl]
  calc _ = p * ∑ e ∈ (F.cell e₀ s).executions, S.law.mass e * F.alive e s := by simp only [mul_sum, mul_rotate' p]
    _ ≤ (F.cell e₀ s).likelihood i x * ∑ e ∈ (F.cell e₀ s).executions, S.law.mass e * F.alive e s :=
        mul_le_mul_of_nonneg_right (likely e₀ happens) (sum_nonneg fun e _ => sandwich.alive_nonneg e _)
    _ ≤ ∑ e ∈ (F.cell e₀ s).executions, S.law.mass e * 𝟙[x ∈ (F.cell e₀ s).hidden (e.view i s)] :=
        sandwich.heavy_query (e₀.cell_ofEve le _) (F.overlap_le e₀ s) i x
    _ ≤ _ := sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
        (ind_mono fun hidden => O.answered_mono (sdiff_subset.trans (e.knows_mono i le)) hidden) (by positivity)

/-- (Time step), on an event. -/
theorem time_step (known : F.KnownAt s event) (le : s ≤ S.T) {i : Party} (idle : S.active s ≠ i) :
    (S.law.ex fun e => (F.alive e s - F.alive e (s + 1)) * (𝟙[event e] * max 0 (1 - (F.cell e s).badIn e))) ≤
      S.law.ex fun e => ∑ q ∈ e.asks i.other s, ∑ x, O.ω q x * (𝟙[event e] * (F.cell e s).likelihood i x) := by
  refine F.ex_le_ex_of_cells s fun e₀ => ?_
  by_cases happens : event e₀ <;>
    simp +contextual only [known e₀, happens, ind_true, ind_false, one_mul, zero_mul, mul_zero, sum_const_zero, le_refl]
  refine le_of_eq_of_le (sum_congr rfl fun e he => ?_)
    ((sandwich.time_step (e₀.cell_ofEve le _) (F.overlap_le e₀ s) i idle).trans_eq (sum_congr rfl fun e he => ?_))
  · rw [alive_sub_alive, F.cell_eq he le_rfl, mul_assoc]
  · rw [F.cell_eq he le_rfl]

/-- (Output). -/
theorem output :
    (S.law.ex fun e => F.alive e S.T * (𝟙[e.secret .alice = e.secret .bob] * max 0 (1 - (F.cell e S.T).badIn e))) ≤
      S.law.ex fun e => 𝟙[(F.cell e S.T).guess = e.secret .bob] := by
  refine F.ex_le_ex_of_cells S.T fun e₀ => le_of_eq_of_le (sum_congr rfl fun e he => ?_)
    ((sandwich.output (e₀.cell_ofEve le_rfl _) (F.overlap_le e₀ S.T) rfl).trans_eq (sum_congr rfl fun e he => ?_))
  · rw [F.cell_eq he le_rfl, mul_assoc, alive]
  · rw [F.cell_eq he le_rfl]

end Family
end MerkleOptimal.Stepwise
