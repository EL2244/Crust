import ManyRounds.Hint.Receiver.Answers
import ManyRounds.Hint.Receiver.Companions

/-! # Decrypting the covered ciphertexts

The receiver works back from the last round. Once she knows the probed entries of all rounds after j + 1, she can decrypt
the covered ciphertexts of stage j down to the outputs of round j + 1. Among them are the probes of that stage, which
give her the probed entries of round j + 1. -/

noncomputable section
namespace ManyRounds.Receiver
open Pke Finset Function Classical Lists Observer Observer.Decides

variable {D u R c : ℕ} {C : Design D u} (L : Lists C R)

/-- The outputs of the S-boxes of round i, for the plaintext p. -/
def outputs (key : C.Key R) (i : ℕ) (p : State D C.K) : State D C.K := substitute (key.layer i) (key.state i p)

/-- From the outputs z of round i, the next n rounds use only probed entries and lead to y. -/
def Leads (key : C.Key R) : ℕ → ℕ → State D C.K → State D C.K → Prop
  | 0, _, z, y => z = y
  | n + 1, i, z, y => (∀ β, ∃ a ∈ L.probes i, C.mix i z β = C.round i (key.layer i) (C.probe i β a) β) ∧
      Leads key n (i + 1) (substitute (key.layer (i + 1)) (C.mix i z)) y

variable {L} {key : C.Key R} {n i : ℕ} {p z y : State D C.K}

/-- Such a path can be followed in either direction. -/
theorem Leads.outputs_iff (h : Leads L key n i z y) (last : i + n = R) : outputs key i p = z ↔ key.encrypt p = y := by
  induction n generalizing i z with
  | zero =>
    obtain rfl : i = R := last
    obtain rfl : z = y := h
    exact Iff.rfl
  | succ n ih =>
    exact ((substitute_injective (key.layer (i + 1))).comp (C.mix_injective i)).eq_iff.symm.trans (ih h.2 (by omega))

theorem leads_of_covered {j : ℕ} (covered : Covered L.probes key j p) (later : j < i) (last : i + n = R) :
    Leads L key n i (outputs key i p) (key.encrypt p) := by
  induction n generalizing i with
  | zero =>
    obtain rfl : i = R := last
    exact rfl
  | succ n ih => exact ⟨covered i later (by omega), ih (Nat.lt_succ_of_lt later) (by omega)⟩

variable (P : ∀ j : Fin R, L.Placement j) {j : Fin R}

/-- Some ciphertext of a batch can be decrypted, and has the output w in the cell β of round j + 1. -/
def Reveals (reason : L.Shown j) (β : Cell D) (w : Word C.K) (ω : L.Outcome) : Prop :=
  ∃ k y z, z β = w ∧ OnRecord P R R ω j (.shown (reason, k) y) ∧ Leads L ω.key (R - (j + 1)) (j + 1) z y

/-- A batch whose members share the input σ reveals the entry at σ. -/
theorem reveals_iff {P : ∀ j : Fin R, L.Placement j} {ω : L.Outcome} (good : Good P ω) {reason : L.Shown j} {β : Cell D}
    {σ w : Word C.K} (input : ∀ k, ω.key.state (j + 1) ((P j).selected ω.key (ω.pools j) (.inr (reason, k))) β = σ) :
    Reveals P reason β w ω ↔ (ω.key.layer (j + 1) β).1 σ = w := by
  constructor
  · rintro ⟨k, y, z, rfl, ⟨-, shown⟩, leads⟩
    rw [← (leads.outputs_iff (by omega)).2 shown, ← input k]
    rfl
  · rintro rfl
    obtain ⟨k, covered⟩ := (good.served j).batch reason
    exact ⟨k, _, outputs ω.key (j + 1) _, congrArg _ (input k), ⟨j.2, rfl⟩,
      leads_of_covered covered (Nat.lt_succ_self _) (by omega)⟩

theorem decides_reveals
    (leads : ∀ z y, (party P (view P R R)).Decides c fun ω => Leads L ω.key (R - (j + 1)) (j + 1) z y)
    (reason : L.Shown j) (β : Cell D) (w : Word C.K) : (party P (view P R R)).Decides (c + 20) (Reveals P reason β w) :=
  (any fun k => any fun y => any fun z : State D C.K => provided (z β = w) fun _ =>
    (decides_onRecord P R R j (.shown (reason, k) y)).and (leads z y)).mono

theorem probe_asked {a : Word C.K × Word C.K} (listed : a ∈ L.probes i) (β γ : Cell D) : C.probe i β a γ ∈ L.asked i := by
  rw [Design.probe, update_apply, Pi.single_apply]
  split
  · exact (probes_asked listed).1
  split
  · exact (probes_asked listed).2
  · exact zero_asked

theorem decides_leads (large : Large R D u) (last : i + n = R) (z y : State D C.K) :
    (party P (view P R R)).Decides (110 + 50 * n) fun ω => Leads L ω.key n i z y := by
  induction n generalizing i z y with
  | zero => exact (Decides.const _ (z = y)).mono
  | succ n ih =>
    let j : Fin R := ⟨i, by omega⟩
    have later := ih (i := i + 1) (by omega)
    have reveals := decides_reveals P (c := 110 + 50 * n) (j := j) (by rwa [show R - (j + 1) = n by simp only [j]; omega])
    have probed (β : Cell D) (a : L.probes i) := (hasAnswers_view large P j.2).round (x := C.probe i β a.1)
      ((Allowed.single (large.unrestricted_spare i (β 1) 0) _).update (large.unrestricted_spare i (β 0) 0) _)
      (probe_asked a.2 β) fun x => C.mix i z β = x β
    refine (any fun z' : State D C.K => (all fun β => any fun a : L.probes i =>
      (probed β a).and (reveals (.probe β a.1 a.2) β (z' β))).and (later z' y)).of_iff fun ω good => ?_
    have entry (β : Cell D) (a : L.probes i) (w : Word C.K) :=
      reveals_iff (j := j) (w := w) good (probe_entry (good.served j) a.2 β)
    constructor
    · rintro ⟨z', entries, leads⟩
      obtain rfl : substitute (ω.key.layer (i + 1)) (C.mix i z) = z' := funext fun β =>
        let ⟨a, input, revealed⟩ := entries β
        (congrArg _ input).trans ((entry β a _).1 revealed)
      exact ⟨fun β => let ⟨a, input, _⟩ := entries β; ⟨a.1, a.2, input⟩, leads⟩
    · rintro ⟨inputs, leads⟩
      refine ⟨_, fun β => ?_, leads⟩
      obtain ⟨a, listed, input⟩ := inputs β
      exact ⟨⟨a, listed⟩, input, (entry β ⟨a, listed⟩ _).2 (congrArg _ input.symm)⟩

end ManyRounds.Receiver
