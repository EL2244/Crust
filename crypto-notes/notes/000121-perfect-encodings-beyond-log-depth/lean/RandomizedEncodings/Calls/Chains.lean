import RandomizedEncodings.Calls.Rules

/-! # Chains of links

Links are applied one after another. Every predicate on the way needs a whole batch of labels, so we keep track of the
width of a chain: the number of predicates that have keys at one time. -/

noncomputable section

namespace RandomizedEncodings

open Complexity Finset

variable {Y ι : Type}

/-- `Chain ϰ ρ w τ S Z`: `τ` links, each with the depth `ϰ` and the rate `2 ^ ρ`, lead from `S` into `Z` through sets of
at most `2 ^ w` predicates. -/
def Chain (ϰ ρ w : ℕ) : ℕ → Set (Y → F2) → Set (Y → F2) → Prop
  | 0, S, Z => S ⊆ Z
  | τ + 1, S, Z => (∃ M : Finset (Y → F2), S ⊆ ↑M ∧ #M ≤ 2 ^ w) ∧
      ∃ S', (∀ ψ ∈ S, Link ϰ (2 ^ ρ) ψ S') ∧ Chain ϰ ρ w τ S' Z

namespace Chain

variable {ϰ ϰ' ρ ρ' w w' e τ τ' : ℕ} {S S' Z Z' : Set (Y → F2)} {ψ : Y → F2}

theorem of_link (h : Link ϰ (2 ^ ρ) ψ Z) : Chain ϰ ρ w 1 {ψ} Z :=
  ⟨⟨{ψ}, by simp, by simpa using Nat.one_le_two_pow⟩, Z, by simpa using h, fun _ h => h⟩

theorem of_subset (h : Chain ϰ ρ w τ S Z) (hS : S' ⊆ S) : Chain ϰ ρ w τ S' Z := by
  cases τ with
  | zero => exact fun _ hψ => h (hS hψ)
  | succ τ =>
    obtain ⟨⟨M, hM, hw⟩, next, link, rest⟩ := h
    exact ⟨⟨M, hS.trans hM, hw⟩, next, fun ψ hψ => link ψ (hS hψ), rest⟩

theorem mono (h : Chain ϰ ρ w τ S Z) (hw : w ≤ w') (hZ : Z ⊆ Z') : Chain ϰ ρ w' τ S Z' := by
  induction τ generalizing S with
  | zero => exact fun _ hψ => hZ (h hψ)
  | succ τ ih =>
    obtain ⟨⟨M, hM, hcard⟩, next, link, rest⟩ := h
    exact ⟨⟨M, hM, hcard.trans (Nat.pow_le_pow_right two_pos hw)⟩, next, link, ih rest⟩

theorem append (h : Chain ϰ ρ w τ S S') (h' : Chain ϰ ρ w τ' S' Z) : Chain ϰ ρ w (τ + τ') S Z := by
  induction τ generalizing S with
  | zero => rw [zero_add]; exact h'.of_subset h
  | succ τ ih =>
    obtain ⟨width, next, link, rest⟩ := h
    rw [Nat.add_right_comm]
    exact ⟨width, next, link, ih rest⟩

/-- Trivial links make a chain longer. -/
theorem lengthen (h : Chain ϰ ρ w τ {ψ} Z) (hτ : τ ≤ τ') : Chain ϰ ρ w τ' {ψ} Z := by
  induction τ', hτ using Nat.le_induction with
  | base => exact h
  | succ τ' _ ih =>
    rw [add_comm]
    exact (of_link (Link.of_label Nat.one_le_two_pow (Set.mem_singleton ψ) fun _ _ e => e)).append ih

theorem split (h : Chain ϰ ρ w (τ' + τ) S Z) : ∃ S', Chain ϰ ρ w τ S S' ∧ Chain ϰ ρ w τ' S' Z := by
  induction τ generalizing S with
  | zero => exact ⟨S, fun _ h => h, h⟩
  | succ τ ih =>
    obtain ⟨width, next, link, rest⟩ := h
    obtain ⟨S', first, second⟩ := ih rest
    exact ⟨S', ⟨width, next, link, first⟩, second⟩

/-- Chains can run side by side. -/
theorem union {I : Finset ι} (hI : #I ≤ 2 ^ e) {S : ι → Set (Y → F2)} (h : ∀ i ∈ I, Chain ϰ ρ w τ (S i) Z) :
    Chain ϰ ρ (e + w) τ (⋃ i ∈ I, S i) Z := by
  classical
  induction τ generalizing S with
  | zero => exact Set.iUnion₂_subset h
  | succ τ ih =>
    choose! M hM hw using fun i hi => (h i hi).1
    choose! next link rest using fun i hi => (h i hi).2
    refine ⟨⟨I.biUnion M, (Set.iUnion₂_mono hM).trans coe_biUnion.superset, ?_⟩, _, fun ψ hψ => ?_, ih rest⟩
    · rw [pow_add]
      exact (card_biUnion_le_card_mul I M _ hw).trans (Nat.mul_le_mul_right _ hI)
    · obtain ⟨i, hi, hψ⟩ := Set.mem_iUnion₂.1 hψ
      exact (link i hi ψ hψ).mono le_rfl le_rfl (subset_set_biUnion_of_mem hi)

/-- Chains from each of at most `2 ^ e` predicates make a chain from all of them. -/
theorem each {I : Finset ι} (hI : #I ≤ 2 ^ e) {φ : ι → Y → F2} (h : ∀ i ∈ I, Chain ϰ ρ w τ {φ i} Z) :
    Chain ϰ ρ (e + w) τ (φ '' ↑I) Z :=
  (union hI h).of_subset (Set.image_eq_iUnion φ I).subset

/-- A chain that ends in at most `2 ^ e` predicates is continued from each of them. -/
theorem bind {M : Finset (Y → F2)} (h : Chain ϰ ρ w τ S ↑M) (hM : #M ≤ 2 ^ e) (hw : w ≤ e + w')
    (h' : ∀ φ ∈ M, Chain ϰ ρ w' τ' {φ} Z) : Chain ϰ ρ (e + w') (τ + τ') S Z :=
  (h.mono hw subset_rfl).append ((each (φ := id) hM h').of_subset fun φ hφ => ⟨φ, hφ, rfl⟩)

/-- A chain of `r * g` links is cut into `r` groups of `g`, which are numbered from the end. -/
theorem groups {r g : ℕ} (h : Chain ϰ ρ w (r * g) S Z) :
    ∃ 𝒮 : ℕ → Set (Y → F2), 𝒮 r = S ∧ 𝒮 0 ⊆ Z ∧ ∀ i < r, Chain ϰ ρ w g (𝒮 (i + 1)) (𝒮 i) := by
  induction r generalizing S with
  | zero => exact ⟨fun _ => S, rfl, by rw [zero_mul] at h; exact h, by simp⟩
  | succ r ih =>
    rw [Nat.succ_mul] at h
    obtain ⟨_, first, rest⟩ := h.split
    obtain ⟨𝒮, rfl, bottom, links⟩ := ih rest
    refine ⟨fun i => if i ≤ r then 𝒮 i else S, by simp, by simpa using bottom, fun i hi => ?_⟩
    obtain hi | rfl : i + 1 ≤ r ∨ i = r := by omega
    · simpa [hi, show i ≤ r by omega] using links i hi
    · simpa using first

end Chain

end RandomizedEncodings
