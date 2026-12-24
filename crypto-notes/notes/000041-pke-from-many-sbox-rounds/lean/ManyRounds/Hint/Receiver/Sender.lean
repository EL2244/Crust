import ManyRounds.Hint.Receiver.Answers
import ManyRounds.Hint.Slots

/-! # The sender's work

Before stage j the sender sees, for each member of a pool that is still alive, its state in round j and its ciphertext.
That is enough to select plaintexts. Once he has the answers, he can take the retained members through the round. -/

noncomputable section
namespace ManyRounds.Receiver
open Pke Finset Function Classical Lists Observer Observer.Decides

variable {D u R : ℕ} {C : Design D u} {L : Lists C R} (P : ∀ j : Fin R, L.Placement j) (j : Fin R)

theorem decides_member {i : ℕ} (due : i ≤ j) (σ : L.Slot j) (k : Fin (poolSize R D u))
    (φ : State D C.K → State D C.K → Prop) : (party P (view P i i)).Decides 20 fun ω =>
      Alive L.kept ω.key i (ω.pools j σ k) ∧ φ (ω.key.state i (ω.pools j σ k)) (ω.key.encrypt (ω.pools j σ k)) :=
  (any fun x => any fun y => provided (φ x y) fun _ => decides_onRecord P i i j (.member σ k x y)).of_iff fun _ _ =>
    ⟨fun ⟨_, _, h, _, alive, state, ciphertext⟩ => ⟨alive, by rwa [state, ciphertext]⟩,
      fun ⟨alive, h⟩ => ⟨_, _, h, due, alive, rfl, rfl⟩⟩

private theorem pick_iff {α : Type} [Zero α] {n : ℕ} (X : Finset α) (pool : Fin n → α) (φ : α → Prop) :
    (∃ k, (pool k ∈ X ∧ φ (pool k)) ∧ ¬∃ l, l < k ∧ pool l ∈ X) ∨ (φ 0 ∧ ¬∃ k, pool k ∈ X ∧ ¬∃ l, l < k ∧ pool l ∈ X) ↔
      φ (pick X pool) := by
  by_cases h : ∃ k, pool k ∈ X ∧ ¬∃ l, l < k ∧ pool l ∈ X
  · have picked {k} (mem : pool k ∈ X) (first : ¬∃ l, l < k ∧ pool l ∈ X) : pick X pool = pool k :=
      pick_eq mem fun l lt mem => first ⟨l, lt, mem⟩
    rw [or_iff_left fun none => none.2 h]
    obtain ⟨k, mem, first⟩ := h
    exact ⟨fun ⟨_, both, first⟩ => picked both.1 first ▸ both.2, fun holds => ⟨k, ⟨mem, picked mem first ▸ holds⟩, first⟩⟩
  · rw [pick, dite_eq_right fun ⟨k, mem, first⟩ => h ⟨k, mem, fun ⟨l, lt, mem⟩ => first l lt mem⟩]
    exact ⟨fun either => either.elim (fun ⟨k, both, first⟩ => absurd ⟨k, both.1, first⟩ h) And.left, fun z => .inr ⟨z, h⟩⟩

/-- He finds the first candidate for any request. -/
theorem decides_pick (σ : L.Slot j) (ρ : Request C) (φ : State D C.K → State D C.K → Prop) :
    (party P (view P j j)).Decides 50 fun ω =>
      φ (ω.key.state j (pick (candidates L.kept ω.key j ρ) (ω.pools j σ)))
        (ω.key.encrypt (pick (candidates L.kept ω.key j ρ) (ω.pools j σ))) := by
  have candidate (k) := decides_member P j le_rfl σ k fun x _ => ρ.MetBy j x
  have first (k) := (any fun l => provided (l < k) fun _ => candidate l).not
  refine ((any fun k => (decides_member P j le_rfl σ k fun x y => ρ.MetBy j x ∧ φ x y).and (first k)).or
    (provided (φ 0 0) fun _ => (any fun k => (candidate k).and (first k)).not)).of_iff fun ω _ => ?_
  have zero : ω.key.encrypt 0 = 0 := by rw [Design.Key.encrypt, Design.Key.state_zero_plaintext, substitute_zero]
  refine Iff.trans ?_ (pick_iff (candidates L.kept ω.key j ρ) (ω.pools j σ) fun p => φ (ω.key.state j p) (ω.key.encrypt p))
  simp only [mem_candidates, zero, Design.Key.state_zero_plaintext, and_assoc]

/-- The request for a companion depends only on the state of its mask and on a guessed word. -/
theorem request_companion {j : ℕ} (P : L.Placement j) (m : L.Mask j) (β : Cell D) (k : Fin (repeats R D u j)) :
    ∃ ρ : State D C.K → L.Guess j → Request C, ∀ key pools,
      P.request key pools (.inr (.companion m β, k)) = ρ (key.state j (P.mask key pools m)) (L.guess key j) :=
  let τ := m.1.test
  let w := P.2 (P.position m)
  ⟨fun x g => ⟨{τ.column, τ.partner, β 0, β 1}, fun γ =>
    if C.column j γ = τ.column ∨ C.column j γ = τ.partner then
      (if β (τ.half + 1) = τ.partner then τ.place j w 0
        else τ.place j w m.1.input + Pi.single (C.spare j τ.partner 1) (g.2.1 τ.partner τ.half)) γ
    else x γ⟩, fun _ _ => rfl⟩

/-- So he knows the ciphertexts of all selected plaintexts. -/
theorem decides_selected (σ : L.Slot j) (y : State D C.K) :
    (party P (view P j j)).Decides 80 fun ω => ω.key.encrypt ((P j).selected ω.key (ω.pools j) σ) = y := by
  have picked (ρ : Request C) := decides_pick P j σ ρ fun _ z => z = y
  have fixed (ρ : Request C) (same : ∀ key pools, (P j).request key pools σ = ρ) :
      (party P (view P j j)).Decides 80 fun ω => ω.key.encrypt ((P j).selected ω.key (ω.pools j) σ) = y :=
    (picked ρ).of_iff fun _ _ => by rw [Placement.selected, same]
  rcases σ with m | ⟨⟨m, β⟩ | ⟨π, a, _⟩ | ⟨β, a, _⟩, k⟩
  · exact fixed ((P j).requestAt ((P j).position m) m.1.input) fun _ _ => rfl
  · obtain ⟨ρ, same⟩ := request_companion (P j) m β k
    have state (x) := decides_pick P j (.inl m) ((P j).requestAt ((P j).position m) m.1.input) fun z _ => z = x
    have guess (g) : (party P (view P j j)).Decides 0 fun ω => L.guess ω.key j = g := decides_onRecord P j j j (.guess g)
    have found := cases state fun x => cases guess fun g => picked (ρ x g)
    exact found.of_iff fun _ _ => by rw [Placement.selected, same, Placement.mask]
  · exact fixed ((P j).requestAt π (Pi.single (C.spare j π.1.column 0) a)) fun _ _ => rfl
  · exact fixed ⟨{β 0, β 1}, C.probe j β a⟩ fun _ _ => rfl

theorem decides_maskBit (m : L.Mask j) : (party P (view P j j)).Decides 90 fun ω => maskBit P ω j m = 1 :=
  (cases (decides_selected P j (.inl m)) fun y => decides_onRecord P j j j (.hash m y)).mono

theorem decides_record (i : Fin R) (note : L.Note i) :
    (party P (view P j j)).Decides 100 fun ω => OnRecord P j (j + 1) ω i note := by
  have old := decides_onRecord P j j i note
  have earlier_or_now (h : (i : ℕ) < j + 1) : (i : ℕ) < j ∨ i = j := by omega
  cases note with
  | guess | hash | answer => exact old.mono
  | shown σ y =>
    refine provided _ fun h => ?_
    rcases earlier_or_now h with h | rfl
    · exact old.of_iff fun _ _ => and_iff_right h
    · exact (decides_selected P i (.inr σ) y).mono
  | difference m =>
    refine provided _ fun h => ?_
    rcases earlier_or_now h with h | rfl
    · exact old.of_iff fun _ _ => and_iff_right h
    · exact ((decides_maskBit P i m).iff (decides_maskBit P i (m.1, m.2.1, m.2.2.1, 0))).not.of_iff fun _ _ =>
        not_iff_eq_one _ _
  | member σ k x y =>
    refine provided _ fun h => ?_
    exact (decides_member P i (Nat.le_of_succ_le h) σ k fun x' y' => Retained L.kept j x' ∧ x' = x ∧ y' = y).of_iff
      fun _ _ => by rw [alive_succ, and_assoc]

/-- The sender computes his record, the seeds and the number of answers yes. -/
theorem sender_asks : (party P (view P j j)).Writes 150 fun ω =>
    ((dialogue P).record j ω, (dialogue P).seed j ω, (dialogue P).count j ω) := by
  have record : (party P (view P j j)).Writes 140 ((dialogue P).record j) :=
    (Writes.table fun f : L.Fact => (decides_record P j f.1 f.2).writes).mono
  have seed : (party P (view P j j)).Writes 140 ((dialogue P).seed j) :=
    (Writes.table fun e => Writes.table fun k => parity fun g => decides_maskBit P j (e, k, g, 0)).of_eq
      fun _ _ => by simp only [bitOf_bit_eq_one]; rfl
  have count : (party P (view P j j)).Writes 140 ((dialogue P).count j) := by
    refine (Writes.table fun w => (property (f := fun ω : L.Outcome => L.guess ω.key j)
      (fun g => decides_onRecord P j j j (.guess g)) fun g => g.2.2 = w).writes).of_eq fun ω _ => funext fun w => ?_
    simp only [Dialogue.count, dialogue, bitOf_eq_one, Lists.guess, Fin.ext_iff]
  exact (record.pair (seed.pair count)).mono

/-- From his record and the answers, he computes the data of the next stage. -/
theorem sender_advances (large : Large R D u) :
    (party P fun ω => ((dialogue P).record j ω, (dialogue P).answer j ω)).Writes 160 (view P (j + 1) (j + 1)) := by
  let O := party P fun ω => ((dialogue P).record j ω, (dialogue P).answer j ω)
  have record (i : Fin R) (note : L.Note i) : O.Decides 0 fun ω => OnRecord P j (j + 1) ω i note :=
    seen (fun x => x.1 ⟨i, note⟩) fun _ => rfl
  have has : HasAnswers O j := ⟨large, j.2, fun _ good => good.fingerprints, fun e => seen (fun x => x.2 e) fun _ => rfl,
    fun g => record j (.guess g)⟩
  suffices next : ∀ i note, O.Decides 120 fun ω => OnRecord P (j + 1) (j + 1) ω i note from
    (Writes.table fun f : L.Fact => (next f.1 f.2).writes).mono
  intro i note
  have old := record i note
  cases note with
  | guess | hash | shown | difference => exact old.mono
  | answer e =>
    refine provided _ fun h => ?_
    rcases (by omega : (i : ℕ) < j ∨ i = j) with h | rfl
    · exact old.of_iff fun _ _ => and_iff_right h
    · exact (has.answer e).mono
  | member σ k x' y =>
    refine (any fun x => provided (Allowed x ∧ Retained L.kept j x) fun h =>
      (record i (.member σ k x y)).and (has.round h.1 (fun β => kept_asked (h.2 β).1) (· = x'))).of_iff fun ω _ => ⟨?_, ?_⟩
    · rintro ⟨_, _, ⟨due, alive, rfl, ciphertext⟩, state⟩
      exact ⟨due, alive, state, ciphertext⟩
    · rintro ⟨due, alive, state, ciphertext⟩
      exact ⟨_, ⟨(alive_succ.1 alive).1.allowed, (alive_succ.1 alive).2⟩, ⟨due, alive, rfl, ciphertext⟩, state⟩

end ManyRounds.Receiver
