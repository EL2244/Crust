import OneWayHelp.Separation.OneWorld
import OneWayHelp.Separation.Schedule
import Shared.Cryptography.Ideal.Simulation

/-!
# Hiding the attacks inside the helper

In a semi-black-box separation the adversary has no oracle of its own, so its table has to be part of the implementation
(Section 13.3). We put it where honest executions never look: in the answers of `dec` for the all-zero key of Alice.

A construction can read the tables that are hidden at smaller parameters, so the puzzle that it poses depends on them.
We therefore prepare an attack for every possible *past*, that is, for every content of those tables. The one that is
hidden is the attack for the past that actually occurs. The schedule is so sparse that there are few pasts.
-/

noncomputable section
namespace OneWayHelp
open Cryptography Filter

/-! ## The helper with hidden tables -/

/-- A table for each security parameter. -/
abbrev Hidden : Type := ∀ κ, Reply κ → Reply κ

/-- The paper's `Z*`. -/
def hide (Z : ∀ κ, Helper κ) (H : Hidden) (κ : Param) : Helper κ :=
  { Z κ with dec := fun q => if q.1 = 0 then some (H κ q.2.2) else (Z κ).dec q }

theorem implements_hide {Z : World} (accurate : ∀ κ, (Z κ).Accurate) (H : Hidden) :
    helper.Implements (hide Z.toHelper H) := fun κ => (accurate κ).hasTables_with 0 fun _ ne => ite_eq_right ne

/-- A query is either for `dec` or for one of the other functions. -/
theorem Helper.ask_cases {κ : Param} (x : Query (Helper κ)) :
    (∀ (Z : Helper κ) dec, ask { Z with dec := dec } x = ask Z x) ∨
      ∃ q, ∃ f : Option (KeyB κ) → Answer (Helper κ), ∀ Z : Helper κ, ask Z x = f (Z.dec q) := by
  obtain (_ | _ | _ | q) | _ := x
  case inl.inr.inr.inr => exact .inr ⟨q, fun b => .inl (.inr (.inr (.inr b))), fun _ => rfl⟩
  all_goals exact .inl fun _ _ => rfl

/-- A query goes either to the helper or to one entry of a hidden table. -/
theorem ask_hide (x : Query (∀ κ, Helper κ)) : (∀ Z H, ask (hide Z H) x = ask Z x) ∨
    ∃ (m : Reply x.1) (f : Reply x.1 → Answer (∀ κ, Helper κ)), ∀ Z H, ask (hide Z H) x = f (H x.1 m) := by
  obtain ⟨tag, layer⟩ : ∃ tag : Answer (Helper x.1) → Answer (∀ κ, Helper κ),
    ∀ Z : ∀ κ, Helper κ, ask Z x = tag (ask (Z x.1) x.2) := ⟨fun a => ⟨x.1, a⟩, fun _ => rfl⟩
  rcases Helper.ask_cases x.2 with other | ⟨q, f, decodes⟩
  · exact .inl fun Z H => by rw [layer, layer, hide, other]
  by_cases zero : q.1 = 0
  · exact .inr ⟨q.2.2, fun b => tag (f (some b)), fun Z H => by simp only [layer, decodes, hide, ite_eq_left zero]⟩
  · exact .inl fun Z H => by simp only [layer, decodes, hide, ite_eq_right zero]

theorem HasSize.hide {α : Type} {s : ℕ} {μ : (∀ κ, Helper κ) → Law α} (h : HasSize s μ) (H : Hidden) :
    HasSize s fun Z => μ (hide Z H) := by
  have each (x : Query (∀ κ, Helper κ)) : ∃ C : QueryAlg _ _ (Answer (∀ κ, Helper κ)), ∀ Z : ∀ κ, Helper κ,
      C.run (ask Z) = ask (OneWayHelp.hide Z H) x ∧ (C.asked (ask Z)).Sublist [x] := by
    rcases ask_hide x with same | ⟨m, f, fixed⟩
    · exact ⟨.query x, fun Z => ⟨(same Z H).symm, .refl _⟩⟩
    · exact ⟨.ret (f (H x.1 m)), fun Z => ⟨(fixed Z H).symm, List.nil_sublist _⟩⟩
  choose C answers fewer using each
  obtain ⟨A, draws, small⟩ := h
  refine ⟨A.map (QueryAlg.subst C), fun Z => by simp only [draws, Law.map_map, QueryAlg.run_subst, answers],
    fun _ mem Z => ?_⟩
  obtain ⟨a, ha, rfl⟩ := Law.mem_support_map.1 mem
  have sub : ((a.subst C).asked (ask Z)).Sublist (a.asked (ask (OneWayHelp.hide Z H))) := by
    rw [QueryAlg.asked_subst, funext (answers · Z)]
    exact (List.Sublist.flatMap_right _ fun x _ => fewer x Z).trans (by rw [List.flatMap_singleton'])
  exact ⟨sub.length_le.trans (small a ha _).1, fun x hx => (small a ha _).2 x (sub.subset hx)⟩

/-! ## The past -/

/-- The tables at the parameters up to `b`. -/
abbrev Past (b : ℕ) : Type := ∀ κ : Param.upTo b, Reply κ.1 → Reply κ.1

def Hidden.past (H : Hidden) (b : ℕ) : Past b := (Param.upTo b).restrict H

/-- The later tables are empty. -/
def Past.extend {b : ℕ} (v : Past b) : Hidden := fun κ => if h : κ.val ≤ b then v ⟨κ, Param.mem_upTo.2 h⟩ else 0

theorem Hidden.extend_past (H : Hidden) (b : ℕ) (κ : Param) : (H.past b).extend κ = if κ.val ≤ b then H κ else 0 := rfl

/-- A bound on the number of entries in these tables. -/
def pastEntries (b : ℕ) : ℕ := ∑ k ∈ Finset.range b, 2 ^ (k + 1) ^ 5

theorem exists_horizon : ∃ h : ℕ → ℕ, Tendsto h atTop atTop ∧
    ∀ κ : Param, h κ + pastEntries (h κ) + Nat.card (Past (h κ)) < κ.val := by
  obtain ⟨h, grows, slow⟩ := exists_slow fun b => b + pastEntries b + Nat.card (Past b) + 1
  have : IsEmpty (Param.upTo 0) := ⟨fun κ => by have := Param.mem_upTo.1 κ.2; have := κ.1.large; omega⟩
  have one : Nat.card (Past 0) = 1 := Nat.card_unique
  exact ⟨h, grows, fun κ => slow κ (by have := κ.large; simp only [one, pastEntries, Finset.sum_range_zero]; omega)⟩

/-- A number that tends to infinity with `κ`, so slowly that the tables up to it are tiny compared with `κ`. -/
def horizon : ℕ → ℕ := exists_horizon.choose

theorem horizon_tendsto : Tendsto horizon atTop atTop := exists_horizon.choose_spec.1

theorem horizon_small (κ : Param) : horizon κ + pastEntries (horizon κ) + Nat.card (Past (horizon κ)) < κ.val :=
  exists_horizon.choose_spec.2 κ

/-- There is one puzzle for each parameter and each past. -/
abbrev Stage : Type := Σ κ : Param, Past (horizon κ)

/-- Its strings are as long as Bob's reply. -/
abbrev Stage.size (j : Stage) : ℕ := j.1.val ^ 5

theorem Stage.few (n : ℕ) : ∃ F : Finset Stage, F.card ≤ n ∧ ∀ j, j.size = n → j ∈ F := by
  classical
  by_cases used : ∃ κ : Param, κ.val ^ 5 = n
  · obtain ⟨κ, rfl⟩ := used
    let := Fintype.ofFinite (Past (horizon κ))
    refine ⟨Finset.univ.image fun v : Past (horizon κ) => ⟨κ, v⟩, Finset.card_image_le.trans ?_, ?_⟩
    · have := horizon_small κ
      have := Nat.le_self_pow (n := 5) (by omega) κ.val
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
      omega
    · rintro ⟨κ', v⟩ same
      obtain rfl : κ' = κ := Subtype.ext ((Nat.pow_left_inj (by omega)).1 same)
      exact Finset.mem_image_of_mem _ (Finset.mem_univ v)
  · exact ⟨∅, n.zero_le, fun j h => (used ⟨j.1, h⟩).elim⟩

/-! ## The tables that are actually hidden -/

variable (active : Param → Bool)

/-- At each active parameter, the answers for the puzzle with the actual past. -/
def actual (t : Answers Stage.size) (κ : Param) (y : Reply κ) : Reply κ :=
  if active κ then t ⟨⟨κ, fun κ' y' => actual t κ'.1 y'⟩, y⟩ else 0
termination_by κ.val
decreasing_by
  have := Param.mem_upTo.1 κ'.2
  have := horizon_small κ
  omega

/-- Once the past is known, one more query gives an entry. -/
theorem Reads.actual {allowed : (Σ j : Stage, Str j.size) → Prop} {κ : Param} {b : ℕ} (le : horizon κ ≤ b)
    (h : ∀ v y, allowed ⟨⟨κ, v⟩, y⟩) (y : Reply κ) : ∃ f : Past b → World → Answers Stage.size → Reply κ,
    (∀ v, Reads allowed 1 (f v)) ∧ ∀ Z t, f (Hidden.past (actual active t) b) Z t = actual active t κ y := by
  by_cases on : active κ
  · exact ⟨fun v _ t => t ⟨⟨κ, fun κ' => v ⟨κ'.1, Param.mem_upTo.2 ((Param.mem_upTo.1 κ'.2).trans le)⟩⟩, y⟩,
      fun v => .table (R := fun p : Σ j : Stage, Str j.size => Str p.1.size) (h _ y),
      fun _ t => by rw [OneWayHelp.actual, ite_eq_left on]; rfl⟩
  · exact ⟨fun _ _ _ => 0, fun _ => .const 0, fun _ t => by rw [OneWayHelp.actual, ite_eq_right on]⟩

theorem reads_past (b : ℕ) :
    Reads (·.1.size ≤ b ^ 5) (pastEntries b) fun _ (t : Answers Stage.size) => Hidden.past (actual active t) b := by
  induction b with
  | zero =>
    exact (Reads.const fun _ => 0).congr fun _ _ => funext fun κ => by
      have := Param.mem_upTo.1 κ.2; have := κ.1.large; omega
  | succ b ih =>
    replace ih := ih.mono_allowed (allowed' := (·.1.size ≤ (b + 1) ^ 5)) fun _ h => h.trans (by gcongr; omega)
    rw [show pastEntries (b + 1) = pastEntries b + 2 ^ (b + 1) ^ 5 from Finset.sum_range_succ ..]
    by_cases new : ∃ κ : Param, κ.val = b + 1
    · obtain ⟨κ, hκ⟩ := new
      choose f once right using Reads.actual active (allowed := (·.1.size ≤ (b + 1) ^ 5)) (κ := κ) (b := b)
        (by have := horizon_small κ; omega) fun _ _ => (congrArg (· ^ 5) hκ).le
      refine ((ih.bind fun v => (Reads.pi fun y => once y v).map fun table =>
        Hidden.past (Function.update v.extend κ table) (b + 1)).mono ?_).congr fun Z t => funext fun ⟨κ', le⟩ => ?_
      · rw [card_str, mul_one, hκ]
      · by_cases same : κ' = κ
        · subst same
          exact (Function.update_self ..).trans (funext fun y => right y Z t)
        · have := Param.mem_upTo.1 le
          have := Subtype.val_injective.ne same
          exact (Function.update_of_ne same ..).trans ((Hidden.extend_past ..).trans (ite_eq_left (by omega)))
    · refine ((ih.map fun v => Hidden.past v.extend (b + 1)).mono (Nat.le_add_right ..)).congr fun _ _ =>
        funext fun κ => (Hidden.extend_past ..).trans (ite_eq_left ?_)
      exact Nat.le_of_lt_succ ((Param.mem_upTo.1 κ.2).lt_of_ne fun h => new ⟨_, h⟩)

/-- An entry of the table hidden at `κ` takes at most `κ` queries. -/
theorem reads_actual (κ : Param) (y : Reply κ) :
    Reads (·.1.size ≤ κ.val ^ 5) κ.val fun _ (t : Answers Stage.size) => actual active t κ y := by
  have small := horizon_small κ
  obtain ⟨f, once, right⟩ := Reads.actual active (allowed := (·.1.size ≤ κ.val ^ 5)) le_rfl (fun _ _ => le_rfl) y
  exact ((((reads_past active (horizon κ)).mono_allowed fun _ h => h.trans (Nat.pow_le_pow_left (by omega) 5)).bind
    once).mono (by omega)).congr right

end OneWayHelp
