import Superquadratic.Messages.Sampling
/-!
# Outcomes and messages (Section 12)

There are seven random tables, each with a random index. The sender of a message sees all the tables but only some of the
indices. We look for a set of outcomes that realizes most values of the seven selected entries, and on which every message
is a function of the entries whose indices its sender sees. This file ends with the case in which no sender sees an index.

Nothing in this section refers to proofs. The indices form any finite group ι, and the words any finite set G. Where the
paper speaks of the seven even zones, we speak of their seven tables.
-/
namespace Superquadratic
variable {ι G : Type}

/-- Seven tables and seven indices. -/
abbrev Outcome (ι G : Type) := (Fin 7 → ι → G) × (Fin 7 → ι)

/-- The selected entries v(ω). -/
def selectedEntries (ω : Outcome ι G) (t : Fin 7) : G := ω.1 t (ω.2 t)

structure Message (ι G : Type) where
  /-- The tables whose indices the sender sees. -/
  sees : Finset (Fin 7)
  {Value : Type}
  send : Outcome ι G → Value
  dependsOn : ∀ V, DependsOn (fun i => send (V, i)) sees

/-- Senders who see three, two, one and no indices are allowed Q, Q², Q⁴ and Q⁸ bits. -/
def Message.Bounded (Q : ℕ) (M : Message ι G) : Prop := HasBits M.send (Q ^ 2 ^ (3 - M.sees.card))

/-- On the set B, the message is a function of the entries whose indices its sender sees. -/
def Message.DeterminedOn (M : Message ι G) (B : Set (Outcome ι G)) : Prop :=
  ∀ ω ∈ B, ∀ ω' ∈ B, (∀ t ∈ M.sees, selectedEntries ω t = selectedEntries ω' t) → M.send ω = M.send ω'

variable [Finite G] [Nonempty G]

/-- The outcomes in B select at least 6/7 of all the vectors of seven words. -/
def SelectsMost (B : Set (Outcome ι G)) : Prop := (unif (Fin 7 → G)).pr (· ∉ selectedEntries '' B) ≤ 1 / 7

/-- The conclusion of Lemma 12.1, for the messages 𝓜 and the set A of good outcomes. -/
def Determinable (𝓜 : Set (Message ι G)) (A : Set (Outcome ι G)) : Prop :=
  ∃ B ⊆ A, SelectsMost B ∧ ∀ M ∈ 𝓜, M.DeterminedOn B

variable [Fintype ι] [AddGroup ι] {A : Set (Outcome ι G)}

/-- A summary of the tables that is much shorter than they are has a value that leaves most vectors of entries possible.
The reason is that the tables are a sample of vectors, and the summary is a hypothesis about that sample. -/
theorem exists_summary_selectsMost {Y : Type*} {summary : (Fin 7 → ι → G) → Y} {ℓ : ℕ} (short : HasBits summary ℓ)
    (long : 28 ^ 3 * (ℓ + 1) ≤ Fintype.card ι) (likely : (unif (Outcome ι G)).pr (· ∉ A) ≤ 1 / 14) :
    ∃ y, SelectsMost {ω | ω ∈ A ∧ summary ω.1 = y} := by
  let Missed (y : Y) (v : Fin 7 → G) : Prop := v ∉ selectedEntries '' {ω | ω ∈ A ∧ summary ω.1 = y}
  -- For fixed indices i, the vectors v(V, i + j) are independent samples that make up the tables V.
  have fixed (i : Fin 7 → ι) : ((unif (Fin 7 → ι → G)).ex fun V => (unif (Fin 7 → G)).pr (Missed (summary V))) ≤
      ((unif (Fin 7 → ι → G)).ex fun V => (unif ι).pr fun j => (V, fun t => i t + j) ∉ A) + 1 / 14 := by
    let tables : (ι → Fin 7 → G) ≃ (Fin 7 → ι → G) :=
      ⟨fun x t j => x (-i t + j) t, fun V j t => V t (i t + j), fun _ => by simp, fun _ => by simp⟩
    rw [← ex_unif_equiv tables, ← ex_unif_equiv tables]
    refine (sampling_bound Missed (short.comp tables) (by norm_num) long).trans (add_le_add ?_ (by norm_num))
    exact Law.ex_mono _ fun x => Law.pr_mono _ fun j missed good =>
      missed ⟨_, ⟨good, rfl⟩, funext fun t => by simp [selectedEntries, tables]⟩
  have shift (V : Fin 7 → ι → G) : ((unif (Fin 7 → ι)).ex fun i => (unif ι).pr fun j => (V, fun t => i t + j) ∉ A) =
      (unif (Fin 7 → ι)).pr fun i => (V, i) ∉ A :=
    calc _ = (unif ι).ex fun j => (unif (Fin 7 → ι)).pr fun i => (V, fun t => i t + j) ∉ A := Law.ex_comm _ _ _
      _ = _ := (Law.ex_congr _ fun j => pr_unif_comp (law_add_right fun _ : Fin 7 => j) fun i => (V, i) ∉ A).trans
          (Law.ex_const _ _)
  have average := (unif (Fin 7 → ι)).const_le_ex fixed
  rw [Law.ex_add, Law.ex_const, Law.ex_comm] at average
  simp only [shift] at average
  rw [pr_unif_prod] at likely
  obtain ⟨V, hV⟩ := (unif (Fin 7 → ι → G)).exists_le_ex fun V => (unif (Fin 7 → G)).pr (Missed (summary V))
  exact ⟨summary V, hV.trans (by linarith)⟩

/-- **Lemma 12.1, the case d = 0.** Together, the messages are one summary of the tables. -/
theorem determinable_of_blind {𝓜 : Finset (Message ι G)} {Q : ℕ} (blind : ∀ M ∈ 𝓜, M.sees = ∅)
    (bounded : ∀ M ∈ 𝓜, M.Bounded Q) (long : 28 ^ 3 * (𝓜.card * Q ^ 8 + 1) ≤ Fintype.card ι)
    (likely : (unif (Outcome ι G)).pr (· ∉ A) ≤ 1 / 14) : Determinable 𝓜 A := by
  have short : HasBits (fun V (M : 𝓜) => M.1.send (V, 0)) (Fintype.card 𝓜 * Q ^ 8) := .pi fun M =>
    ((bounded M M.2).comp fun V => (V, 0)).mono (by rw [blind M M.2]; rfl)
  rw [Fintype.card_coe] at short
  obtain ⟨y, most⟩ := exists_summary_selectsMost short long likely
  refine ⟨_, fun _ h => h.1, most, fun M hM ω hω ω' hω' _ => ?_⟩
  have ignores (ω : Outcome ι G) : M.send ω = M.send (ω.1, 0) := M.dependsOn ω.1 (by simp [blind M hM])
  rw [ignores ω, ignores ω']
  exact congrFun (hω.2.trans hω'.2.symm) ⟨M, hM⟩

end Superquadratic
