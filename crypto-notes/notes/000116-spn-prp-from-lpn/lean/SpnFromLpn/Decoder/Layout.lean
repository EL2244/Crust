import SpnFromLpn.Decoder.Syndrome
import SpnFromLpn.Decoder.Windows

/-!
# Switching the decoders on (Steps 5 and 6)

Each segment holds a corrector, and each instruction of a corrector has an interval in which a guard executes it. The
reduction adds up samples to form the syndrome, and adds the bits of the syndrome to the positions of the guards.
-/

noncomputable section
namespace SpnFromLpn.Decoder
open Complexity

/-- There is a sample for each parity of each position, and one for each copy of a share of the syndrome. -/
abbrev Sample (Γ ρ : Type) (T Λ L : ℕ) : Type := Coordinate ρ T Λ L ⊕ Wire Γ ρ T L

/-- The target, and the random bits that split the syndrome into shares. -/
abbrev Coins (Γ ρ : Type) (T L : ℕ) : Type := Γ × (Entry Γ ρ T L → Fin T → F2)

variable {Γ ρ : Type} [Group Γ] [Fintype Γ] [Fintype ρ] {τ : (ρ → F2) → Γ} {T Λ n W : ℕ}

/-- The programs. They are fixed before anything is drawn. -/
structure Layout (τ : (ρ → F2) → Γ) (T Λ n W : ℕ) where
  /-- The instruction of a corrector that belongs to an interval. -/
  main : Fin (T * Λ) → Instruction Γ ρ (Wire Γ ρ T (n * W))
  /-- The program that the interval runs. -/
  guard : Fin (T * Λ) → Fin n → Instruction Γ ρ (Wire Γ ρ T (n * W))
  numbered : Numbered Γ ρ T Λ (n * W)
  corrects : ∀ k (s : Situation Γ ρ T Λ (n * W)), (total fun i => (main (place k i)).value τ s.word) =
    correction (damaged s.errors) (fun I => total (s.factor τ I)) s.target k
  guards : ∀ I w, (total fun i => (guard I i).value τ w) = onlyIf (¬Alarm w (block I)) ((main I).value τ w)
  /-- A guard reads its alarm and one more bit. -/
  reads : ∀ I i j, (guard I i).reads = some j → (∃ y, j.1 = .inr (.segment (block I), y)) ∨ (main I).reads = some j

namespace Layout

/-! The errors of the samples are `E`, the orders of the deck are `u`, and the coins are `c`. -/

variable [NeZero T] (D : Layout τ T Λ n W) (E : Sample Γ ρ T Λ (n * W) → F2) (u : Fin (T * Λ * (n * W)) → Γ)
  (c : Coins Γ ρ T (n * W))

/-- The guards are found among the orders. -/
def labels : Labels Γ ρ T Λ (n * W) := fun I => label (D.guard I) (part u I)

/-- The syndrome that the decoders are meant to read. -/
def message : Entry Γ ρ T (n * W) → F2 := syndrome c.1 (D.labels u) fun z => E (.inl z)

/-- The noisy copies of its shares, which they do read. -/
def word (j : Wire Γ ρ T (n * W)) : F2 := share (c.2 j.1) (D.message E u c j.1) j.2.1 + E (.inr j)

/-- The changes in the cuts of the interval `I`. -/
def changesIn (I : Fin (T * Λ)) : Fin (n * W) → ρ → F2 :=
  changes (D.guard I) (part u I) (fun o i => E (.inl (I, o, i))) (D.word E u c)

/-- The changes in all the cuts. -/
def allChanges (j : Fin (T * Λ * (n * W))) : ρ → F2 := D.changesIn E u c (block j) (offset j)

/-- The effect of the interval `I` on the cards. -/
def effect (I : Fin (T * Λ)) : Γ := total (exchanges τ (part u I) (D.changesIn E u c I))

theorem exchanges_place (I : Fin (T * Λ)) (o : Fin (n * W)) :
    exchanges τ u (D.allChanges E u c) (place I o) = exchanges τ (part u I) (D.changesIn E u c I) o := by
  simp only [exchanges, allChanges, block_place, offset_place, part]

/-- The reduction can make these changes without seeing the errors. -/
theorem isAffine (j : Fin (T * Λ * (n * W))) (i : ρ) : IsAffine fun E => D.allChanges E u c j i := by
  have message (p : Entry Γ ρ T (n * W)) : IsAffine fun E => D.message E u c p := by
    obtain γ | ⟨q, y, y'⟩ := p <;> simp only [message, syndrome, parity] <;> fun_prop
  have word (k : Option (Wire Γ ρ T (n * W))) : IsAffine fun E => wire (D.word E u c) k := by
    obtain _ | k := k <;> simp only [wire, Option.elim, word, share] <;> fun_prop
  exact (IsAffine.apply (Sum.inl (block j, offset j, i))).add
    ((word (D.labels u (block j) (offset j)).reads).mul_const ((D.labels u (block j) (offset j)).cut i))

/-- Thanks to the extra samples, the sums are linearly independent. -/
theorem surjective : Function.Surjective fun E => D.allChanges E u c := by
  intro d
  let e (z : Coordinate ρ T Λ (n * W)) : F2 := d (place z.1 z.2.1) z.2.2 + (D.labels u z.1 z.2.1).switch 0 z.2.2
  let E : Sample Γ ρ T Λ (n * W) → F2 := Sum.elim e fun j => share (c.2 j.1) (syndrome c.1 (D.labels u) e j.1) j.2.1
  have silent : D.word E u c = 0 := funext fun j => ZModModule.add_self (E (.inr j))
  refine ⟨E, funext fun j => ?_⟩
  obtain ⟨I, o, rfl⟩ := exists_place j
  simp only [allChanges, block_place, offset_place, changesIn, silent]
  exact add_add_cancel_right (d (place I o)) ((D.labels u I o).switch 0)

variable {E}

/-- With fewer than `T` errors, the decoders face a situation that they are made for. -/
def situation (few : hammingNorm E < T) : Situation Γ ρ T Λ (n * W) where
  target := c.1
  labels := D.labels u
  errors z := E (.inl z)
  word := D.word E u c
  few := (hammingNorm_part_le E Sum.inl_injective).trans_lt few
  encodes p := readsOne_share (ν := fun k => E (.inr (p, k)))
    ((hammingNorm_part_le E (f := fun k => .inr (p, k)) fun _ _ => by simp).trans_lt few) (c.2 p) (D.message E u c p)

variable {u}

/-- If all the guards are found, then the intervals without errors behave as planned (facts (A) and (B) of Step 6). -/
theorem repaired (hτ : IsCut τ) (few : hammingNorm E < T) (full : ∀ I, Full (part u I)) :
    Repaired (damaged fun z => E (.inl z)) (D.effect E u c) c.1 := by
  have alarm : ∀ k, Alarm (D.word E u c) k ↔ ¬Clean (damaged fun z => E (.inl z)) k :=
    (D.situation u c few).alarm_iff D.numbered
  have intact (I : Fin (T * Λ)) (hI : I ∉ damaged fun z => E (.inl z)) :
      D.effect E u c I = onlyIf (Clean (damaged fun z => E (.inl z)) (block I)) ((D.main I).value τ (D.word E u c)) := by
    have correct : (fun o i => E (.inl (I, o, i))) = 0 :=
      funext₂ fun o i => by_contra fun h => hI (mem_damaged.2 ⟨(o, i), h⟩)
    rw [effect, changesIn, correct, total_changes hτ (full I), D.guards, alarm, not_not]
  refine ⟨fun I hI hit => (intact I hI).trans (onlyIf_neg hit), fun k clean => ?_⟩
  refine (total_congr fun i => ?_).trans (D.corrects k (D.situation u c few))
  exact (intact _ fun hI => clean _ hI (block_place k i)).trans (onlyIf_pos (by rwa [block_place]))

/-- **The errors cancel:** the exchanges multiply to the target. -/
theorem reaches_target (hτ : IsCut τ) (few : hammingNorm E < T) (full : ∀ I, Full (part u I)) :
    total (exchanges τ u (D.allChanges E u c)) = c.1 := by
  obtain ⟨k, first⟩ :=
    exists_minimal_of_wellFoundedLT _ (exists_missed ((card_damaged_le _).trans_lt (D.situation u c few).few) block)
  rw [total_blocks]
  simp only [exchanges_place]
  exact (D.repaired c hτ few full).total_eq first

end Layout
end SpnFromLpn.Decoder
