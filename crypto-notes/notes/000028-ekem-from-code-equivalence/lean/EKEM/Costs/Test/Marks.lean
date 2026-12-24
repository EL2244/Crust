import EKEM.Costs.Hashing
import EKEM.Straight.Matrices
import EKEM.ChosenCiphertexts.Simulation
import EKEM.Scheme.Lists

/-! # Step 6: recognizing the pair of a challenge

The state of a run has the number of challenges so far, and a slot for each with its pair `(id, K)`. A question is
compared with all 2³² slots. This needs no table, so it can be done in superposition. -/

noncomputable section
namespace EKEM.Test
open Complexity

/-- Whether the challenge has been requested, whether that was under the embedded key, and its pair. -/
abbrev Slot : Type := Bool × Bool × (Fin 784 → Bool)

abbrev State : Type := Fin (maxChallenges + 1) × (Fin maxChallenges → Slot)

theorem len_slot : len Slot = 786 := by simp only [len_prod, len_fun, len_bool, Fintype.card_fin]

theorem len_count : len (Fin (maxChallenges + 1)) ≤ 33 := len_fin_le (by rw [maxChallenges_def]; omega)

theorem len_state : len State ≤ 787 * 2 ^ 32 := by
  refine len_prod.trans_le ((Nat.add_le_add_right len_count _).trans ?_)
  simp only [len_fun (α := Slot), len_slot, Fintype.card_fin]
  norm_num [maxChallenges_def]

variable {U : ℕ} (sim : Simulation U) (i₀ : Fin U)

def usedPair (c : Index U) : List Bool := keyId sim.hash (sim.pk c.1) ++ encodeMessage (sim.message c)

def blank : Slot := (false, false, fun _ => false)

def slot (j : Fin maxChallenges) (i : ℕ) : Slot :=
  if h : i < U then (true, ⟨i, h⟩ = i₀, fun k => padded (usedPair sim (⟨i, h⟩, j)) k) else blank

def state (s : Record) : State :=
  (⟨min s.length maxChallenges, by omega⟩, fun j => s[j.val]?.elim blank (slot sim i₀ j))

theorem bit_state_nil (j : Idx State) : bit j (state sim i₀ []) = 0 := by
  obtain j | ⟨_, _ | _ | _⟩ := j
  · change ((min 0 maxChallenges / 2 ^ _ : ℕ) : F2) = 0
    simp
  all_goals rfl

/-- The pair `p` is in a slot with the given flag. -/
def listed (flag : Slot → Bool) (s : State) (p : Fin 784 → Bool) : Bool :=
  ∃ j, (flag (s.2 j) && decide ((s.2 j).2.2 = p)) = true

theorem slot_pair (i : Fin U) (j) {p x} (hp : List.ofFn p = x) :
    (slot sim i₀ j i).2.2 = p ↔ x = keyId sim.hash (sim.pk i) ++ encodeMessage (sim.message (i, j)) := by
  have length : (usedPair sim (i, j)).length = 784 := by simp [usedPair, keyId, longId, length_encodeMessage]
  rw [slot, dite_eq_left i.2]
  dsimp only
  rw [← List.ofFn_inj, hp, ← first_eq_ofFn, first_padded length, eq_comm, usedPair]

theorem listed_state {flag : Slot → Bool} {among : Fin U → Prop} (zero : flag blank = false)
    (hflag : ∀ i p, flag (true, decide (i = i₀), p) = true ↔ among i) {s kind q x} {p : Fin 784 → Bool}
    (h : sim.pairOf kind q = some x) (hp : List.ofFn p = x) :
    listed flag (state sim i₀ s) p = true ↔ ∃ i, among i ∧ sim.marksFor i s kind q := by
  have set (i : Fin U) (j) : flag (slot sim i₀ j i) = true ↔ among i := by rw [slot, dite_eq_left i.2, hflag]
  have same (i j) := slot_pair sim i₀ i j hp
  clear hp
  simp only [listed, Simulation.marksFor, Record.Used, h, Option.some.injEq, decide_eq_true_eq, Bool.and_eq_true]
  simp only [state]
  constructor
  · rintro ⟨j, on, eq⟩
    cases used : s[j.val]? <;> rw [used] at on eq
    · exact absurd (zero.symm.trans on) Bool.false_ne_true
    case some i =>
      by_cases lt : i < U
      · exact ⟨⟨i, lt⟩, (set ⟨i, lt⟩ j).1 on, j, used, (same ⟨i, lt⟩ j).1 (by simpa using eq)⟩
      · simp [slot, lt, zero] at on
  · rintro ⟨i, hi, j, used, eq⟩
    refine ⟨j, ?_⟩
    simp [used, set, same, hi, ← eq]

variable {X : Type} {Γ : Access X} {S : Set (X → F2)} {t u : ℕ}

open Classical in
/-- Given the pair that a question contains, if any, decide whether it is marked. -/
theorem computes_marks {sim : X → Simulation U} {s : X → Record} {kind} {q p : X → List Bool} {ok : X → Bool}
    (hs : Computes Γ S (fun x => state (sim x) i₀ (s x)) 0) (hok : Computes Γ S ok t) (hp : Writes Γ S p 784 u)
    (eq : ∀ x, (sim x).pairOf kind (q x) = if ok x then some (p x) else none) (le : t + u ≤ 2 ^ 42) :
    Computes Γ S (fun x => decide ((sim x).marksFor i₀ (s x) kind (q x))) (45 * 9514 ^ 3) ∧
      Computes Γ S (fun x => decide ((sim x).marks (s x) kind (q x))) (45 * 9514 ^ 3) := by
  obtain ⟨v, hv, bits⟩ := hp
  have test {flag : Slot → Bool} (proj : IsProj flag) (among : Fin U → Prop) (zero : flag blank = false)
      (hflag : ∀ i p, flag (true, decide (i = i₀), p) = true ↔ among i) {P : X → Prop}
      (hP : ∀ x, P x ↔ ∃ i, among i ∧ (sim x).marksFor i (s x) kind (q x)) :
      Computes Γ S (fun x => decide (P x)) (45 * 9514 ^ 3) := by
    have circuit : HasCirc (fun r : State × (Fin 784 → Bool) => listed flag r.1 r.2) _ := .decideExists fun j =>
      .boolOp Bool.and (IsProj.hasCirc (s := 0) (proj.comp (by fun_prop)))
        (.decideEq (IsProj.hasCirc (s := 0) (by fun_prop)) (IsProj.hasCirc (s := 0) (by fun_prop)))
    refine ((hok.and ((hs.pair hv).circuit circuit)).congr fun x => Bool.eq_iff_iff.2 ?_).mono ?_
    · have eq := eq x
      rw [decide_eq_true_eq, hP]
      cases h : ok x <;> rw [h] at eq
      · simp [Simulation.marksFor, eq]
      · exact listed_state _ i₀ zero hflag eq (bits x)
    · simp only [len_fun, len_bool, Fintype.card_fin]
      simp only [maxChallenges_def]
      omega
  exact ⟨test (flag := (·.2.1)) (by fun_prop) (· = i₀) rfl (by simp) (by simp),
    test (flag := (·.1)) (by fun_prop) (fun _ => True) rfl (by simp) (by simp [Simulation.marks])⟩

end EKEM.Test
