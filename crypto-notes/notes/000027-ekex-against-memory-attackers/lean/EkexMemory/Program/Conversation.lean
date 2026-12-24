import EKEX.Program.Dialogue

/-! # Many turns at once

eKEX builds a conversation one message at a time. The variant ends with several hundred short messages, so here is a rule for all of them
together. If the parties have drawn their coins beforehand, these messages are a function of their two memories. It is then enough that
each party can compute its own part of that function from its memory and the earlier parts. -/

noncomputable section
namespace EkexMemory
open Complexity EKEX EKEX.Program
set_option synthInstance.maxSize 4000
variable {Ω J α β γ A B C M N : Type} [Fintype J] [Bits α] [Bits β] [Bits γ] [Bits A] [Bits B] [Bits C] [Bits M] [Bits N] {s t u n now : ℕ}
  {turn : Idx M → ℕ} {time : Idx N → ℕ}

theorem from_trans {known : Ω → α} {f : Ω → β} {g : Ω → γ} (hf : From known f s) (hg : From f g t) : From known g (s + t) :=
  From.mono (@HasCirc.comp Ω Ω γ (writtenAs known) (writtenAs f) _ _ _ g id hg hf) (add_comm t s).le

/-- At each time of the given parity, what is said follows from the party's `own` memory and what was said before. -/
def Speaks (time : Idx N → ℕ) (parity : ℕ) (own : Ω → A) (said : Ω → N) (s : ℕ) : Prop :=
  ∀ t, t % 2 = parity → From (fun ω => (own ω, part (time · < t) (said ω))) (fun ω => part (time · = t) (said ω)) s

/-- One circuit may serve for all times, if it is given the messages `upTo` the present one. -/
theorem Speaks.of_program {parity : ℕ} {own : Ω → A} {said : Ω → N} {upTo : ℕ → N → β} (early : ∀ t, From (part (time · < t)) (upTo t) 0)
    {program : A × β → N} (circuit : HasCirc program s)
    (right : ∀ ω j, time j % 2 = parity → bit j (said ω) = bit j (program (own ω, upTo (time j) (said ω)))) : Speaks time parity own said s := by
  intro t mine
  let known (ω : Ω) := (own ω, part (time · < t) (said ω))
  have heard : From known (fun ω => upTo t (said ω)) 0 := (early t).rewire said (.snd known) (.refl _)
  refine ((((From.wires (.fst known)).pair heard).apply circuit).mono (by omega)).rewire id (.refl _) ?_
  rintro ⟨⟨j, rfl⟩, _⟩
  exact ⟨j, fun ω => right ω j mine⟩

theorem party_converses {coins : Ω → C} {said : Ω → J → M} {memory : Ω → J → A} {new : Ω → J → N} {start parity : ℕ}
    (h : Party (fun i : Idx (J → M) => turn i.2) now coins said memory s) (few : Fintype.card J ≤ n) (past : ∀ i : Idx (J → M), turn i.2 < start)
    (speaks : ∀ j, Speaks time parity (memory · j) (new · j) u) (mine : (start + now) % 2 = parity) :
    Party (fun i : Idx (J → M × N) => Sum.elim turn (start + time ·) i.2) now coins (fun ω j => (said ω j, new ω j)) memory (s + n * u) := by
  refine ⟨fun t own => ?_, (h.knows.mono (by omega)).rewire id ((Among.refl _).prod fun i => ⟨⟨i.1, .inl i.2⟩, fun _ => rfl⟩) (.refl _)⟩
  rcases lt_or_ge t start with early | late
  · refine ((h.speaks t own).mono (by omega)).rewire id ((Among.refl _).prod fun i => ⟨⟨⟨⟨i.1.1.1, .inl i.1.1.2⟩, i.1.2⟩, ()⟩, fun _ => rfl⟩) ?_
    rintro ⟨⟨⟨j, i | i⟩, e⟩, _⟩
    exacts [⟨⟨⟨⟨j, i⟩, e⟩, ()⟩, fun _ => rfl⟩, absurd (show start + time i = t from e) (by omega)]
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le late
  refine from_trans (f := fun ω => (memory ω, fun j => part (time · < t) (new ω j))) (From.pair (t := 0) ?_ (.wires ?_)) ?_
  · exact h.knows.rewire id ((Among.refl _).prod fun i => ⟨⟨⟨⟨i.1, .inl i.2⟩, (past i).trans_le late⟩, ()⟩, fun _ => rfl⟩) (.refl _)
  · exact fun i => ⟨.inr ⟨⟨⟨i.1, .inr i.2.1.1⟩, Nat.add_lt_add_left i.2.1.2 _⟩, ()⟩, fun _ => rfl⟩
  have each : From (fun ω => (memory ω, fun j => part (time · < t) (new ω j))) (fun ω j => part (time · = t) (new ω j)) (n * u) :=
    letI := writtenAs fun ω => (memory ω, fun j => part (time · < t) (new ω j))
    Circuit.table _ few fun j => From.rewire (known' := fun ω => (memory ω, fun j => part (time · < t) (new ω j))) (speaks j t (by omega)) id
      (Among.prod (fun i => ⟨⟨j, i⟩, fun _ => rfl⟩) fun i => ⟨⟨j, i⟩, fun _ => rfl⟩) (.refl _)
  refine each.rewire id (.refl _) ?_
  rintro ⟨⟨⟨j, i | i⟩, e⟩, _⟩
  exacts [absurd e ((past ⟨j, i⟩).trans_le late).ne, ⟨⟨j, ⟨i, Nat.add_left_cancel e⟩, ()⟩, fun _ => rfl⟩]

/-- **A conversation without coins,** of `2 * length` turns, in each of many runs. -/
theorem converse {μ : Law ((J → M) × (J → A) × (J → B))} (h : Program.Dialogue (fun i : Idx (J → M) => turn i.2) now μ s)
    (few : Fintype.card J ≤ n) (talk : A × B → N) {length : ℕ} (ends : ∀ j, time j < 2 * length) (first : Speaks time 0 Prod.fst talk u)
    (second : Speaks time 1 Prod.snd talk u) :
    Program.Dialogue (fun i : Idx (J → M × N) => Sum.elim turn (now + time ·) i.2) (now + 2 * length)
      (μ.map fun x => (fun j => (x.1 j, talk (x.2.1 j, x.2.2 j)), x.2)) (s + n * u) := by
  obtain ⟨C, D, _, _, a, b, play, ha, hb, close, one, other⟩ := h.parties
  let memories (j : J) (c : C × D) := ((play c).2.1 j, (play c).2.2 j)
  refine ⟨?_, C, D, _, _, a, b, fun c => (fun j => ((play c).1 j, talk (memories j c)), (play c).2), ha.mono (by omega), hb.mono (by omega), ?_,
    (party_converses one few h.past (fun j t mine => (first t mine).rewire (memories j) (.refl _) (.refl _)) (by omega)).mono (by omega) le_rfl,
    (party_converses other few h.past (fun j t mine => (second t mine).rewire (memories j) (.refl _) (.refl _)) (by omega)).mono (by omega) le_rfl⟩
  · rintro ⟨j, i | i⟩
    exacts [(h.past ⟨j, i⟩).trans_le (Nat.le_add_right ..), Nat.add_lt_add_left (ends i) _]
  exact (congrArg (Close _ · _) (Law.map_map ..)).mp
    ((close.map fun x => (fun j => (x.1 j, talk (x.2.1 j, x.2.2 j)), x.2)).mono (error_mono (by omega)))

end EkexMemory
