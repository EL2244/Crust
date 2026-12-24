import ManyRounds.Hint.Receiver.Lines
import ManyRounds.Hint.Slots

/-! # The shown plaintexts use the entries that they are meant to

The input of a cell in round j + 1 depends on just two columns of round j, and a request prescribes both. -/

noncomputable section
namespace ManyRounds.Receiver
open Pke Finset Function Classical Lists

variable {D u R j : ℕ} {C : Design D u} {L : Lists C R} {key : C.Key R} {τ : Test D (seedLength R D u)}
  {β γ : Cell D} {b b' : State D C.K} {P : L.Placement j} {pools : L.Pools j}

theorem zero_outside_column (asks : L.Asks j τ b) (outside : C.column j γ ≠ τ.column) (large : Large R D u) : b γ = 0 := by
  obtain ⟨-, -, β, column, σ, -, one, rfl⟩ := asks
  rw [update_of_ne fun same => outside (by rw [same, column]),
    Pi.single_eq_of_ne fun same => outside (by rw [same, large.column_spare])]

theorem partner_cell_outside (large : Large R D u) (τ : Test D (seedLength R D u)) (k : Fin 4) :
    C.column j (C.spare j τ.partner k) ≠ τ.column := by
  rw [large.column_spare]
  exact large.partner_ne _ _

/-- A position adds the same amount to the next state, whatever the input is. -/
theorem round_place (large : Large R D u) (asks : L.Asks j τ b) (S : Layer D C.K) (w : Word C.K × Word C.K) :
    C.round j S (τ.place j w b) = C.round j S b + C.round j S (τ.place j w 0) := by
  rw [Test.place, Test.place, zero_add, add_assoc]
  refine C.round_add fun γ => ?_
  by_cases shift : γ = τ.shiftCell C j
  · exact .inl (shift ▸ asks.2.1)
  by_cases position : γ = C.spare j τ.partner 0
  · exact .inl (position ▸ zero_outside_column asks (partner_cell_outside large τ 0) large)
  · exact .inr (by rw [Pi.add_apply, Pi.single_eq_of_ne shift, Pi.single_eq_of_ne position, add_zero])

variable (served : P.Served key pools)
include served

theorem selected_meets (σ : L.Slot j) : (P.request key pools σ).MetBy j (key.state j (P.selected key pools σ)) :=
  (mem_candidates.1 (pick_mem (served.found σ))).2

theorem selected_entry (σ : L.Slot j) (s : Fin 2) (feeds : β s ∈ (P.request key pools σ).columns)
    (feeds' : β (s + 1) ∈ (P.request key pools σ).columns) :
    key.state (j + 1) (P.selected key pools σ) β = C.round j (key.layer j) (P.request key pools σ).values β :=
  halves_ext s (C.round_congr fun γ column => selected_meets served σ γ (by rwa [column]))
    (C.round_congr fun γ column => selected_meets served σ γ (by rwa [column]))

theorem probe_entry {a : Word C.K × Word C.K} (listed : a ∈ L.probes j) (β : Cell D) (k : Fin (repeats R D u j)) :
    key.state (j + 1) (P.selected key pools (.inr (.probe β a listed, k))) β =
      C.round j (key.layer j) (C.probe j β a) β :=
  selected_entry served _ 0 (by simp [Placement.request]) (by simp [Placement.request])

/-- A reference that selects the same line as the question uses the mask's entry of the target. -/
theorem reference_entry (large : Large R D u) (m : L.Mask j) {a : Word C.K} (listed : a ∈ L.references m.1.test.list)
    (same : m.1.test.line key j (Pi.single (C.spare j m.1.test.column 0) a) = m.1.test.line key j m.1.input)
    (k : Fin (repeats R D u j)) :
    key.state (j + 1) (P.selected key pools (.inr (.reference (P.position m) a listed, k))) m.1.test.target =
      key.state (j + 1) (P.mask key pools m) m.1.test.target := by
  have asks := asks_spare large m.1.test 0 (references_asked (j := j) listed)
  have feeds : m.1.test.target m.1.test.half ∈ ({m.1.test.column, m.1.test.partner} : Finset _) := by simp [Test.target]
  have feeds' : m.1.test.target (m.1.test.half + 1) ∈ ({m.1.test.column, m.1.test.partner} : Finset _) := by
    simp [Test.target]
  rw [← P.selected_mask, selected_entry served (.inl m) _ feeds feeds',
    selected_entry served (.inr (.reference (P.position m) a listed, k)) _ feeds feeds']
  show C.round j _ (m.1.test.place j _ (Pi.single (C.spare j m.1.test.column 0) a)) _ =
    C.round j _ (m.1.test.place j _ m.1.input) _
  rw [round_place large asks, round_place large m.1.asks, Pi.add_apply, Pi.add_apply]
  refine congrArg (· + _) (halves_ext m.1.test.half same (C.round_congr fun γ column => ?_))
  have outside : C.column j γ ≠ m.1.test.column := by
    rw [column, Test.target, Cell.fedBy_other]
    exact large.partner_ne _ _
  rw [zero_outside_column asks outside large, zero_outside_column m.1.asks outside large]

/-- In every other cell, the companions for that cell use the mask's entry. -/
theorem companion_entry (large : Large R D u) (m : L.Mask j) (other : β ≠ m.1.test.target) (k : Fin (repeats R D u j)) :
    key.state (j + 1) (P.selected key pools (.inr (.companion m β, k))) β = key.state (j + 1) (P.mask key pools m) β := by
  rw [selected_entry served _ 0 (by simp [Placement.request]) (by simp [Placement.request])]
  refine funext fun s => C.mix_congr fun γ column => ?_
  show (key.layer j γ).1 (if C.column j γ = m.1.test.column ∨ C.column j γ = m.1.test.partner then P.detour key m β γ
    else key.state j (P.mask key pools m) γ) s = (key.layer j γ).1 (key.state j (P.mask key pools m) γ) s
  split
  case isFalse => rfl
  next pinned =>
  have mask : key.state j (P.mask key pools m) γ = m.1.test.place j (P.2 (P.position m)) m.1.input γ :=
    selected_meets served (.inl m) γ (mem_insert.2 (pinned.imp_right mem_singleton.2))
  rw [mask]
  by_cases needs : β (m.1.test.half + 1) = m.1.test.partner
  · -- The detour changes only the column c, which does not feed β.
    have outside : C.column j γ ≠ m.1.test.column := by
      rw [column]
      rcases half_eq_or_other m.1.test.half s with rfl | rfl
      · exact fun h => other (halves_ext _ (h.trans (Cell.fedBy_self ..).symm) (needs.trans (Cell.fedBy_other ..).symm))
      · exact needs ▸ large.partner_ne _ _
    simp only [Placement.detour, ite_eq_left needs, Test.place, Pi.add_apply, zero_outside_column m.1.asks outside large,
      Pi.zero_apply]
  · -- The detour changes only one half of one S-box output, which does not feed β.
    simp only [Placement.detour, ite_eq_right needs, Pi.add_apply]
    by_cases changed : γ = C.spare j m.1.test.partner 1
    · subst changed
      have outside := partner_cell_outside (C := C) (j := j) large m.1.test 1
      obtain rfl : s = m.1.test.half := (half_eq_or_other _ s).resolve_right fun h =>
        needs (by rw [← h, ← column, large.column_spare])
      have empty : m.1.test.place j (P.2 (P.position m)) m.1.input (C.spare j m.1.test.partner 1) = 0 := by
        rw [Test.place, Pi.add_apply, Pi.add_apply, zero_outside_column m.1.asks outside large,
          Pi.single_eq_of_ne ((large.spare_injective j m.1.test.partner).ne (by decide : (1 : Fin 4) ≠ 0)),
          Pi.single_eq_of_ne fun same => outside (by rw [same, Test.shiftCell, large.column_spare]), add_zero, add_zero]
      rw [empty, zero_add, Pi.single_eq_same, Design.Key.oneSided, Equiv.apply_symm_apply, SBox.map_zero]
      exact ite_eq_left rfl
    · rw [Pi.single_eq_of_ne changed, add_zero]

end ManyRounds.Receiver
