import SemiHonest.Short.Phase.Rules

/-!
# From one step to the whole phase

Every estimate about a phase is proved by naming a function of Eve's notes and following it through each of her three rules.
This file has the two principles for that: a property that each rule preserves holds at the end (`invariant`), and the expected
changes of a quantity add up (`ex_run_le`).
-/

noncomputable section
namespace SemiHonest.Short
open Classical Finset

variable {Z I S : Type}

namespace Notes
variable {τ : Notes Z} {z z' : Z}

theorem free_record {c : Bool} : (τ.record z c).Free z' ↔ τ.Free z' ∧ z' ≠ z := by
  by_cases h : z' = z <;> simp [Free, record, Table.set, h]

theorem free_defer {K : Finset Z} : (τ.defer z K).Free z' ↔ τ.Free z' ∧ z' ≠ z := by
  by_cases h : z' = z <;> simp [Free, defer, h]

theorem table_of_record {c : Bool} (h : (τ.record z c).table z' = none) : τ.table z' = none := by
  by_cases e : z' = z <;> simp_all [record, Table.set]

theorem mem_reach_defer {K : Finset Z} : z' ∈ (τ.defer z K).reach z ↔ z' = z ∨ z' ∈ K := by simp [reach, defer]

theorem reach_defer_self {K : Finset Z} (mem : z ∈ K) : (τ.defer z K).reach z = K := by
  ext; rw [mem_reach_defer]; grind

theorem reach_defer_of_ne {K : Finset Z} (ne : z' ≠ z) : (τ.defer z K).reach z' = τ.reach z' := by simp [reach, defer, ne]

theorem Free.covers_iff_mem (free : τ.Free z) {d : Finset Z} : τ.Covers d z ↔ z ∈ d := by
  simp [Covers, reach, free.1, free.2]

end Notes

namespace Phase
variable [Fintype Z] [Fintype I] [Fintype S] (ph : Phase Z I S)

/-- What is known when Eve makes each move. -/
def Applies (τ : Notes Z) : Move Z → Prop
  | .stop => ph.Drifted τ ∨ ∀ z, ¬ph.Releasable τ z ∧ ¬ph.Heavy τ z
  | .release z => ¬ph.Drifted τ ∧ ph.Releasable τ z
  | .query z => ¬ph.Drifted τ ∧ ph.Heavy τ z ∧ ph.Safe τ z
  | .defer z => ¬ph.Drifted τ ∧ ph.Heavy τ z ∧ ¬ph.Safe τ z

theorem applies_move (τ : Notes Z) : ph.Applies τ (ph.move τ) := by
  unfold move
  split_ifs with drifted releasable heavy safe
  · exact .inl drifted
  · exact ⟨drifted, releasable.choose_spec⟩
  · exact ⟨drifted, heavy.choose_spec, safe⟩
  · exact ⟨drifted, heavy.choose_spec, safe⟩
  · exact .inr fun z => ⟨fun h => releasable ⟨z, h⟩, fun h => heavy ⟨z, h⟩⟩

variable {answer : Z → Law Bool}

/-- A property that holds at the start and is preserved by the three rules holds throughout. -/
theorem invariant (P : Notes Z → Prop) (initial : P ph.initial)
    (release : ∀ τ z c, ph.Applies τ (.release z) → P τ → P ((τ.ban z).record z c))
    (query : ∀ τ z c, ph.Applies τ (.query z) → P τ → P (τ.record z c))
    (defer : ∀ τ z K, ph.Applies τ (.defer z) → (∀ z' ∈ K, ph.start.Free z') → P τ → P (τ.defer z K))
    {n : ℕ} : ∀ τ ∈ (ph.after answer n).support, P τ := by
  induction n with
  | zero => simpa [after] using initial
  | succ n ih =>
    intro τ' h
    obtain ⟨τ, reached, step⟩ := Law.mem_support_bind.1 h
    have applies := ph.applies_move τ
    generalize ph.move τ = m at step applies
    cases m with
    | stop =>
      obtain rfl : τ' = τ := by simpa [perform] using step
      exact ih _ reached
    | release z => obtain ⟨c, -, rfl⟩ := Law.mem_support_map.1 step; exact release τ z c applies (ih τ reached)
    | query z => obtain ⟨c, -, rfl⟩ := Law.mem_support_map.1 step; exact query τ z c applies (ih τ reached)
    | defer z =>
      obtain ⟨K, sampled, rfl⟩ := Law.mem_support_map.1 step
      obtain ⟨d, -, rfl⟩ := Law.mem_support_map.1 sampled
      exact defer τ z _ applies (fun _ h => (mem_filter.1 h).2) (ih τ reached)

/-- Public points stay public, no point becomes free again, and a new group consists of points that were free at the start. -/
structure Later (τ : Notes Z) : Prop where
  table : ∀ z, τ.table z = none → ph.start.table z = none
  free : ∀ z, τ.Free z → ph.start.Free z
  group : ∀ z, τ.group z ≠ ph.start.group z → ∀ z' ∈ τ.reach z, ph.start.Free z'

theorem later {n : ℕ} : ∀ τ ∈ (ph.after answer n).support, ph.Later τ := by
  have record (τ : Notes Z) (z c) (h : ph.Later τ) : ph.Later (τ.record z c) :=
    ⟨fun z' e => h.table z' (Notes.table_of_record e), fun z' e => h.free z' (Notes.free_record.1 e).1, h.group⟩
  refine ph.invariant ph.Later ⟨fun _ h => h, fun _ h => h, fun _ h => (h rfl).elim⟩
    (fun τ z c _ h => record (τ.ban z) z c ⟨h.table, h.free, h.group⟩) (fun τ z c _ => record τ z c)
    fun τ z K applies free h => ⟨h.table, fun z' e => h.free z' (Notes.free_defer.1 e).1, fun y new z' mem => ?_⟩
  by_cases e : y = z
  · rcases Notes.mem_reach_defer.1 (e ▸ mem) with rfl | mem
    exacts [h.free _ applies.2.1.1, free z' mem]
  · exact h.group y (by simpa [Notes.defer, e] using new) z' (by rwa [Notes.reach_defer_of_ne e] at mem)

theorem table_eq_none_of_new_group {H : Z → Bool} {τ : Notes Z} {z z' : Z} (hτ : τ ∈ (ph.against H).support)
    (new : τ.group z ≠ ph.start.group z) (hz : z' ∈ τ.reach z) : ph.start.table z' = none :=
  ((ph.later τ hτ).group z new z' hz).1

/-- `f z` if the move treats `z` as a heavy point, and `0` otherwise. -/
def atHeavy (f : Z → ℝ) : Move Z → ℝ
  | .query z | .defer z => f z
  | _ => 0

variable (answer)

/-- The expected sum of `f τ z` over the steps in which Eve, with the notes `τ`, queries or defers a heavy point `z`. -/
def overHeavy (f : Notes Z → Z → ℝ) : ℝ :=
  ∑ n ∈ range ph.params.steps, (ph.after answer n).ex fun τ => atHeavy (f τ) (ph.move τ)

theorem overHeavy_add (f g : Notes Z → Z → ℝ) :
    (ph.overHeavy answer fun τ z => f τ z + g τ z) = ph.overHeavy answer f + ph.overHeavy answer g := by
  simp only [overHeavy, ← sum_add_distrib, ← Law.ex_add]
  exact sum_congr rfl fun n _ => Law.ex_congr _ fun τ => by cases ph.move τ <;> simp [atHeavy]

theorem overHeavy_const_mul (c : ℝ) (f : Notes Z → Z → ℝ) :
    (ph.overHeavy answer fun τ z => c * f τ z) = c * ph.overHeavy answer f := by
  simp only [overHeavy, mul_sum, ← Law.ex_const_mul]
  exact sum_congr rfl fun n _ => Law.ex_congr _ fun τ => by cases ph.move τ <;> simp [atHeavy]

theorem overHeavy_neg (f : Notes Z → Z → ℝ) : (ph.overHeavy answer fun τ z => -f τ z) = -ph.overHeavy answer f := by
  simpa using ph.overHeavy_const_mul answer (-1) f

theorem overHeavy_zero : (ph.overHeavy answer fun _ _ => 0) = 0 := by
  simpa using ph.overHeavy_const_mul answer 0 fun _ _ => 0

/-- If in expectation a release does not raise `Ψ`, and a step at a heavy point `z` raises it by at most `f τ z`, then the phase
raises it by at most the sum of these bounds. -/
theorem ex_run_le (Ψ : Notes Z → ℝ) (f : Notes Z → Z → ℝ)
    (release : ∀ τ z, ph.Releasable τ z → ((answer z).ex fun c => Ψ ((τ.ban z).record z c)) ≤ Ψ τ)
    (query : ∀ τ z, ph.start.Free z → ¬ph.Drifted τ → ph.Heavy τ z → ph.Safe τ z →
      ((answer z).ex fun c => Ψ (τ.record z c)) ≤ Ψ τ + f τ z)
    (defer : ∀ τ z, ph.start.Free z → ¬ph.Drifted τ → ph.Heavy τ z → ¬ph.Safe τ z →
      ((ph.sampleGroup τ z).ex fun K => Ψ (τ.defer z K)) ≤ Ψ τ + f τ z) :
    (ph.run answer).ex Ψ ≤ Ψ ph.initial + ph.overHeavy answer f := by
  unfold run overHeavy
  induction ph.params.steps with
  | zero => simp [after]
  | succ n ih =>
    have step : (ph.after answer (n + 1)).ex Ψ ≤ (ph.after answer n).ex fun τ => Ψ τ + atHeavy (f τ) (ph.move τ) := by
      rw [after, Law.ex_bind]
      refine Law.ex_mono_support _ fun τ reached => ?_
      have free := (ph.later τ reached).free
      have h := ph.applies_move τ
      generalize ph.move τ = m at h
      cases m with
      | stop => exact (add_zero _).ge
      | release z => exact (release τ z h.2).trans (add_zero _).ge
      | query z => exact query τ z (free z h.2.1.1) h.1 h.2.1 h.2.2
      | defer z => exact defer τ z (free z h.2.1.1) h.1 h.2.1 h.2.2
    rw [Law.ex_add] at step
    rw [sum_range_succ]
    linarith

end Phase
end SemiHonest.Short
