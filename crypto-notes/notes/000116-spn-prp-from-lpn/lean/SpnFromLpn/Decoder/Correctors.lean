import SpnFromLpn.Decoder.Syndrome

/-!
# The two kinds of program (Step 4)

A guard executes one instruction unless an alarm sounds. Its length depends only on `T`. A corrector computes the correction
of a segment. Its length depends on the length `L` of an interval as well, but not on the number `Λ` of intervals.
-/

noncomputable section
namespace SpnFromLpn.Decoder
open Complexity Finset Shared

variable {Γ ρ X : Type} {T Λ L B : ℕ}

theorem layers_yes {w : X → Wire Γ ρ T L → F2} (wide : T + Nat.card (Test T) ≤ B) (q : Question ρ T L) (y : Test T) :
    Layers w B 4 fun x => Yes (w x) q y :=
  Layers.any (κ := Test T) (by omega) fun y' => layers_readsOne w (show T ≤ B by omega) (.inr (q, y, y'))

theorem layers_alarm {w : X → Wire Γ ρ T L → F2} (wide : T + Nat.card (Test T) ≤ B) (k : Fin T) :
    Layers w B 5 fun x => Alarm (w x) k :=
  Layers.any (κ := Test T) (by omega) (layers_yes wide (.segment k))

/-- The value of a guard depends only on its alarm and on the bit that its instruction reads. -/
theorem guarded_dependsOn [Group Γ] (τ : (ρ → F2) → Γ) (a : Instruction Γ ρ (Wire Γ ρ T L)) (k : Fin T) :
    DependsOn (fun w => onlyIf (¬Alarm w k) (a.value τ w)) {j | (∃ y, j.1 = .inr (.segment k, y)) ∨ a.reads = some j} := by
  intro w w' same
  have alarm (y c) : w (.inr (.segment k, y), c) = w' (.inr (.segment k, y), c) := same _ (.inl ⟨y, rfl⟩)
  have own : wire w a.reads = wire w' a.reads := by
    cases h : a.reads with
    | none => rfl
    | some j => exact same j (.inr h)
  simp only [Alarm, Yes, alarm, Instruction.value, Instruction.switch, own]

variable [Fintype Γ] [Fintype ρ] {τ : (ρ → F2) → Γ}

omit [Fintype ρ] in
/-- **The guards** are programs of polynomial length. -/
theorem exists_guard [Group Γ] (hτ : IsCut τ) : ∃ length : ℕ → ℕ, PolyBounded length ∧
    ∀ {T L : ℕ} (a : Instruction Γ ρ (Wire Γ ρ T L)) (k : Fin T),
      Program τ (fun w => w) (fun w => onlyIf (¬Alarm w k) (a.value τ w)) (length T) := by
  obtain ⟨length, poly, program⟩ := exists_program_of_layers hτ 6
  refine ⟨fun T => length (T + Nat.card (Test T)), poly.comp ?_, fun a k => program fun γ ne => ?_⟩
  · simp only [Nat.card_prod, Nat.card_fin]
    fun_prop
  · exact (Layers.binary (fun p q => ¬p ∧ q) (layers_alarm le_rfl k)
      (.input a.reads fun b => exchange τ a.order (b • a.cut) = γ)).congr fun _ => onlyIf_eq_iff ne

/-- A bound on everything that the corrector quantifies over. -/
def fanIn (Γ ρ : Type) (T L : ℕ) : ℕ :=
  T + Nat.card (Test T) + L + Nat.card ρ + Nat.card (ρ → F2) + Nat.card (Instruction Γ ρ (Wire Γ ρ T L))

section
variable (small : Numbered Γ ρ T Λ L) (wide : fanIn Γ ρ T L ≤ B)
include small wide

theorem layers_found (q : Question ρ T L) {P : Situation Γ ρ T Λ L → Fin (T * Λ) → Prop}
    (asks : ∀ s I c, q.Holds s.labels (I, c) ↔ P s I) (y : Test T) :
    Layers Situation.word B 4 fun s : Situation Γ ρ T Λ L => Found y (damaged s.errors) (P s) := by
  refine (layers_yes (by unfold fanIn at wide; omega) q y).congr fun s => ?_
  rw [s.yes_iff small]
  refine exists_congr fun I => and_congr_right fun hI => and_congr_right' ?_
  simp only [asks, exists_and_right, mem_damaged.1 hI, true_and]

theorem knows_segment (P : Fin T → Prop) :
    Knows Situation.word B T (fun s : Situation Γ ρ T Λ L => damaged s.errors) 6 fun _ I => P (block I) := by
  intro y
  have few : Nat.card (Fin T) ≤ B := by unfold fanIn at wide; rw [Nat.card_fin]; omega
  have segment (k : Fin T) :=
    knows_of_found (layers_found small wide (.segment k) (P := fun _ I => block I = k) fun _ _ _ => .rfl) y
  exact Layers.select _ _ few segment fun k => .const (P k)

theorem knows_label (o : Fin L) (a : Instruction Γ ρ (Wire Γ ρ T L)) :
    Knows Situation.word B T (fun s : Situation Γ ρ T Λ L => damaged s.errors) 5 fun s I => s.labels I o = a := by
  intro y
  have digit (b : Fin T) := knows_of_found
    (layers_found small wide (.label o b) (P := fun s I => (number (s.labels I o)).testBit b) fun _ _ _ => .rfl) y
  refine (Layers.all (κ := Fin T) (by unfold fanIn at wide; rw [Nat.card_fin]; omega)
    fun b => (digit b).map (· ↔ (number a).testBit b)).congr fun s => ⟨fun e _ => e ▸ .rfl, fun same => ?_⟩
  exact number_injective (eq_of_digits ((number_lt _).trans_le small.instructions)
    ((number_lt _).trans_le small.instructions) fun b => Bool.eq_iff_iff.2 (same b))

theorem knows_errors (o : Fin L) (v : ρ → F2) : Knows Situation.word B T (fun s : Situation Γ ρ T Λ L => damaged s.errors) 5
    fun s I => (fun i => s.errors (I, o, i)) = v := by
  unfold fanIn at wide
  refine fun y => (Layers.all (κ := ρ) (by omega) fun i => (layers_yes (by omega) (.error o i) y).map (· ↔ v i ≠ 0)).congr
    fun s => funext_iff.trans (forall_congr' fun i => ?_)
  simp only [s.situation.yes_iff small, s.isolates.found_iff, Question.Holds, exists_eq_right]
  exact (by decide : ∀ a b : F2, a = b ↔ (a ≠ 0 ↔ b ≠ 0)) _ _

/-- The decoder looks up the label, the errors and the bit that the instruction read. -/
theorem knows_factor [Group Γ] (o : Fin L) (γ : Γ) :
    Knows Situation.word B T (fun s : Situation Γ ρ T Λ L => damaged s.errors) 9 fun s I => s.factor τ I o = γ := by
  intro y
  have label := knows_label small wide o
  have errors := knows_errors small wide o
  unfold fanIn at wide
  exact Layers.select _ _ (by omega) (fun a => (label a y).mono (show 5 ≤ 7 by omega)) fun a =>
    Layers.select _ _ (by omega) (fun v => errors v y) fun v =>
      .input a.reads fun b => exchange τ a.order (v + b • a.cut) = γ

/-- The syndrome locates the damaged intervals. -/
theorem locates : Locates Situation.word B T (fun s : Situation Γ ρ T Λ L => damaged s.errors) 10 where
  small := small.intervals
  few s := (card_damaged_le _).trans_lt s.few
  wide := by unfold fanIn at wide; rw [Nat.card_fin]; omega
  tests := by unfold fanIn at wide; omega
  digits y b v :=
    (layers_found small wide (.digit b v) (P := fun _ I => I.val.testBit b = v) (fun _ _ _ => .rfl) y).mono (by decide)

/-- The alarms tell which segment is the first clean one. -/
theorem layers_chosen (k : Fin T) :
    Layers Situation.word B 6 fun s : Situation Γ ρ T Λ L => Minimal (Clean (damaged s.errors)) k := by
  have tests : T + Nat.card (Test T) ≤ B := by unfold fanIn at wide; omega
  have few : Nat.card (Fin T) ≤ B := by rw [Nat.card_fin]; omega
  have alarm (i : Fin T) : Layers Situation.word B 5 fun s : Situation Γ ρ T Λ L => Alarm s.word i := layers_alarm tests i
  refine (Layers.all few fun i => (alarm i).map fun p => (i = k → ¬p) ∧ (i < k → p)).congr fun s => ?_
  simp only [s.alarm_iff small, not_not, minimal_iff_forall_lt, forall_and, forall_eq]

omit small in
theorem layers_target (γ : Γ) : Layers Situation.word B 3 fun s : Situation Γ ρ T Λ L => s.target = γ := by
  have few : T ≤ B := by unfold fanIn at wide; omega
  refine (layers_readsOne (Situation.word (Λ := Λ)) few (.inl γ : Entry Γ ρ T L)).congr fun s => ?_
  rw [s.encodes]
  simp [syndrome]

end

/-- The correction is a product of two replays and the target, each switched by the alarms. -/
theorem correction_eq {Γ : Type} [Group Γ] (s : Finset (Fin (T * Λ))) (θ : Fin (T * Λ) → Fin L → Γ) (g : Γ) (k : Fin T) :
    correction s (fun I => total (θ I)) g k =
      (total fun I => onlyIf (I ∈ s) (total fun o => onlyIf (Minimal (Clean s) k ∧ block I < k) (θ I o)))⁻¹ *
      onlyIf (Minimal (Clean s) k) g *
      (total fun I => onlyIf (I ∈ s) (total fun o => onlyIf (Minimal (Clean s) k ∧ k < block I) (θ I o)))⁻¹ := by
  have pull (p : Prop) (θ : Fin L → Γ) : (total fun o => onlyIf p (θ o)) = onlyIf p (total θ) := by
    by_cases h : p <;> simp [h]
  by_cases first : Minimal (Clean s) k <;> simp [correction, damage, first, pull]

/-- **The correctors** are programs of polynomial length. -/
theorem exists_corrector [Group Γ] (hτ : IsCut τ) : ∃ length : ℕ → ℕ, PolyBounded length ∧
    ∀ {T Λ L B : ℕ}, Numbered Γ ρ T Λ L → fanIn Γ ρ T L ≤ B → ∀ k : Fin T, Program τ Situation.word
      (fun s : Situation Γ ρ T Λ L => correction (damaged s.errors) (fun I => total (s.factor τ I)) s.target k)
      (length B) := by
  obtain ⟨long, polyLong, replay⟩ := exists_replay hτ 10
  obtain ⟨short, polyShort, program⟩ := exists_program_of_layers hτ 7
  refine ⟨fun B => long B + short B + long B, (polyLong.add polyShort).add polyLong, fun {T Λ L B} small wide k => ?_⟩
  have chosen := layers_chosen small wide k
  have target : Program τ Situation.word
      (fun s : Situation Γ ρ T Λ L => onlyIf (Minimal (Clean (damaged s.errors)) k) s.target) (short B) := by
    refine program fun γ ne => ?_
    have both := Layers.binary And chosen ((layers_target (Λ := Λ) wide γ).mono (by decide))
    exact both.congr fun _ => onlyIf_eq_iff ne
  have side (P : Fin T → Prop) : Program τ Situation.word (fun s : Situation Γ ρ T Λ L => total fun I =>
      onlyIf (I ∈ damaged s.errors) <| total fun o =>
        onlyIf (Minimal (Clean (damaged s.errors)) k ∧ P (block I)) (s.factor τ I o)) (long B) := by
    refine replay _ (locates small wide) (by unfold fanIn at wide; omega) fun o γ ne y => ?_
    have switch := Layers.binary (fun p q => q ∧ p) (knows_segment small wide P y) (chosen.comp _)
    have both := Layers.binary And (switch.mono (show 7 ≤ 9 by decide)) (knows_factor (τ := τ) small wide o γ y)
    exact both.congr fun _ => onlyIf_eq_iff ne
  simp only [correction_eq]
  exact (((side (· < k)).inv hτ).mul target).mul ((side (k < ·)).inv hτ)

end SpnFromLpn.Decoder
