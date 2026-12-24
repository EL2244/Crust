import CostOfPrivacy.Definitions
import Shared.Probability.Concentration.Jensen
import Shared.LinearAlgebra.Logb

/-!
# From entropy to bits (Section 9.3)

If each message is from a prefix-free code, then the messages of a channel, written one after another, are a
prefix-free code for its transcript. By Kraft's inequality their expected length is at least its entropy.
-/

namespace CostOfPrivacy.ThreeParties

open Finset
open Real (logb)

variable {α : Type}

/-- No word is a prefix of the word of another element of `s`. -/
def PrefixFreeOn (word : α → List Bit) (s : Finset α) : Prop := IsAntichain (word · <+: word ·) (s : Set α)

/-- A prefix-free code without the empty word is uniquely decodable. -/
theorem uniquelyDecodable_of_prefixFree {code : Set (List α)} (free : IsAntichain List.IsPrefix code)
    (proper : [] ∉ code) : InformationTheory.UniquelyDecodable code := by
  intro L₁ L₂ h₁ h₂ same
  induction L₁ generalizing L₂ with
  | nil => cases L₂ <;> simp_all
  | cons u L₁ ih =>
    obtain _ | ⟨v, L₂⟩ := L₂
    · simp_all
    rw [List.forall_mem_cons] at h₁ h₂
    rw [List.flatten_cons, List.flatten_cons] at same
    obtain rfl : u = v := (List.prefix_or_prefix_of_prefix ⟨_, same⟩ (List.prefix_append v _)).elim
      (free.eq h₁.1 h₂.1) (free.eq' h₁.1 h₂.1)
    rw [ih L₂ h₁.2 h₂.2 (List.append_cancel_left same)]

/-- Kraft's inequality. Mathlib has it for uniquely decodable codes, which leaves the code whose only word is empty. -/
theorem PrefixFreeOn.kraft {word : α → List Bit} {s : Finset α} (free : PrefixFreeOn word s) :
    ∑ a ∈ s, (1 / 2 : ℝ) ^ (word a).length ≤ 1 := by
  by_cases empty : ∃ a ∈ s, word a = []
  · obtain ⟨a, ha, nil⟩ := empty
    rw [eq_singleton_iff_unique_mem.2 ⟨ha, fun b hb => free.eq' hb ha (by simp [nil])⟩]
    simp [nil]
  have decodable := uniquelyDecodable_of_prefixFree (free.image word fun _ _ h => h) empty
  rw [← coe_image] at decodable
  have := InformationTheory.kraft_mcmillan_inequality decodable
  rwa [sum_image fun a ha b hb e => free.eq ha hb (by simp [e]), ZMod.card, Nat.cast_ofNat] at this

/-- The expected length of a prefix-free code is at least the entropy. -/
theorem PrefixFreeOn.entropy_le {word : α → List Bit} {μ : Law α} (free : PrefixFreeOn word μ.support) :
    μ.entropy ≤ μ.ex fun a => (word a).length := by
  rw [← sub_nonpos, Law.entropy, ← Law.ex_sub]
  calc _ = μ.ex fun a => logb 2 ((1 / 2) ^ (word a).length / μ.mass a) := μ.ex_congr_support fun a ha => by
        rw [Real.logb_div (by positivity) (Law.mass_pos ha).ne', Real.logb_pow, Real.logb_one_div, Real.logb_two_two]
        ring
    _ ≤ logb 2 (μ.ex fun a => (1 / 2) ^ (word a).length / μ.mass a) :=
        μ.jensen_logb fun a ha => div_pos (by positivity) (Law.mass_pos ha)
    _ ≤ 0 := by
        refine Real.logb_nonpos one_lt_two (μ.ex_nonneg _ fun a => by positivity) ?_
        rw [Law.ex_eq_sum_support, sum_congr rfl fun a ha => mul_div_cancel₀ _ (Law.mass_pos ha).ne']
        exact free.kraft

/-- The messages of a transcript, one after another. -/
def bits (transcript : List (List Bit × List Bit)) : List Bit := transcript.flatMap fun m => m.1 ++ m.2

variable {n : ℕ} {π : Protocol 3 n Unit (List Bit)} {i j : Fin 3}

private theorem traffic_succ (e : π.Execution) (t : ℕ) :
    π.traffic e (t + 1) i j = π.traffic e t i j ++ [(π.message e t i j, π.message e t j i)] := by
  simp [Protocol.traffic, List.range_succ]

private theorem bits_succ (e : π.Execution) (t : ℕ) :
    bits (π.traffic e (t + 1) i j) = bits (π.traffic e t i j) ++ π.message e t i j ++ π.message e t j i := by
  simp [traffic_succ, bits]

private theorem bits_prefix (e : π.Execution) {s t : ℕ} (le : s ≤ t) :
    bits (π.traffic e s i j) <+: bits (π.traffic e t i j) := by
  induction le with
  | refl => exact List.prefix_rfl
  | step _ ih => rw [bits_succ, List.append_assoc]; exact ih.trans (List.prefix_append _ _)

/-- Reading from the left, the next message is always the only codeword that fits. -/
theorem prefixFreeOn_bits (h : π.HasPrefixFreeMessages) (ne : i ≠ j) (x : Inputs 2 n) :
    PrefixFreeOn bits ((π.plainRun x).map (π.channel · i j)).support := by
  intro τ hτ τ' hτ' differ (pre : bits τ <+: bits τ')
  obtain ⟨e, he, rfl⟩ := Law.mem_support_map.1 hτ
  obtain ⟨e', he', rfl⟩ := Law.mem_support_map.1 hτ'
  have next {i j t} (ne : i ≠ j) (ht : t < π.rounds) (same : π.traffic e t i j = π.traffic e' t i j) {read all}
      (fits : read ++ π.message e t i j <+: all) (fits' : read ++ π.message e' t i j <+: all) :
      π.message e t i j = π.message e' t i j := by
    obtain ⟨code, free, mem⟩ := h i j ne
    have word := same ▸ mem x e he t ht
    have word' := mem x e' he' t ht
    rcases List.prefix_or_prefix_of_prefix fits fits' with p | p <;> rw [List.prefix_append_right_inj] at p
    exacts [(free _).eq word word' p, (free _).eq' word word' p]
  suffices ∀ t ≤ π.rounds, π.traffic e t i j = π.traffic e' t i j ∧ π.traffic e t j i = π.traffic e' t j i from
    differ (this _ le_rfl).1
  intro t ht
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    obtain ⟨there, back⟩ := ih (by omega)
    have fits := (bits_prefix e ht).trans pre
    have fits' : _ <+: bits (π.channel e' i j) := bits_prefix e' ht
    rw [bits_succ] at fits fits'
    rw [there] at fits
    have first := next ne ht there ((List.prefix_append _ _).trans fits) ((List.prefix_append _ _).trans fits')
    have second := next ne.symm ht back (first ▸ fits) fits'
    simp only [traffic_succ, there, back, first, second, and_self]

/-- The expected number of bits sent is at least the sum of the entropies of the three transcripts. -/
theorem entropy_le_bitsSent (h : π.HasPrefixFreeMessages) (x : Inputs 2 n) :
    ((π.plainRun x).map (π.channel · 0 1)).entropy + ((π.plainRun x).map (π.channel · 0 2)).entropy +
      ((π.plainRun x).map (π.channel · 1 2)).entropy ≤ (π.plainRun x).ex fun e => π.bitsSent e := by
  have each (i j) (ne : i ≠ j := by decide) := (prefixFreeOn_bits h ne x).entropy_le
  refine (add_le_add (add_le_add (each 0 1) (each 0 2)) (each 1 2)).trans_eq ?_
  simp only [Law.ex_map, ← Law.ex_add]
  refine Law.ex_congr _ fun e => ?_
  have length (i j t) : (bits (π.traffic e t i j)).length =
      ∑ s ∈ range t, (π.message e s i j).length + ∑ s ∈ range t, (π.message e s j i).length := by
    induction t with
    | zero => rfl
    | succ t ih => simp only [bits_succ, List.length_append, ih, sum_range_succ]; omega
  simp [Protocol.channel, length, Protocol.bitsSent, sum_filter, Fin.sum_univ_three]
  ring

end CostOfPrivacy.ThreeParties
