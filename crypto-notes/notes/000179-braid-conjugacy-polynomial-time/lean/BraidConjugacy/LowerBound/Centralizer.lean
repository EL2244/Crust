import BraidConjugacy.Leaf.Survey

/-!
# Few braids commute with a stretching braid, apart from its powers

Outside the tubes, a braid that commutes with `f` is known once we know which loop of the list of `f` it takes to which,
and up to which power of `f`. So the powers of `f` have polynomial index among these braids. The paper (Section 20) gets
this from the factors by which they stretch the attracting lamination.
-/

noncomputable section

namespace BraidConjugacy

open Finset Complexity

variable {n : ℕ} {f : Braid}

theorem core_turnedPower_subset (hf : f ∈ Br 0 n) (t : ℤ) (q : ℕ) : core n (turn n ^ t * f ^ q) ⊆ core n f :=
  fun _ h γ hγ a ha fixes => h γ hγ a ha fun k => by
    rw [(((commute_turn hf).zpow_left t).pow_right q).mul_zpow, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_smul,
      ← turns_smul_comm hγ, fixes]

/-- By the pigeonhole principle, two of many braids that commute with `g` agree on a loop of its core, up to full twists
and a power of `g ^ B`. -/
theorem exists_agree_on_core {g : Word} {B P : ℕ} {φ : ℕ → Braid} (hn : 2 ≤ n) (hg : OnStrands 0 n g)
    (stretches : Stretches n (braid g)) (hφ : ∀ i < P, φ i ∈ Br 0 n ∧ Commute (φ i) (braid g)) (pos : 0 < B)
    (many : (survey n g).length * (survey n g).length * B < P) :
    ∃ i < P, ∃ j < P, i ≠ j ∧ ∃ a ∈ core n (braid g), Essential n a ∧
      ∃ (t : ℤ) (m : ℕ), (turn n ^ t * ((φ j)⁻¹ * φ i) * braid g ^ (B * m)) • a = a := by
  choose! c hc deep c' hc' t j image using fun i (hi : i < P) =>
    surveys_match hn hg hg stretches (hφ i hi).1 (mul_inv_eq_of_eq_mul (hφ i hi).2.eq)
  obtain ⟨i, hi, k, hk, ne, le, same⟩ : ∃ i < P, ∃ k < P, i ≠ k ∧ t k ≤ t i ∧
      ((c i, c' i), (t i % B).toNat) = ((c k, c' k), (t k % B).toNat) := by
    obtain ⟨i, hi, k, hk, ne, same⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (s := range P)
      (f := fun i => ((c i, c' i), (t i % B).toNat)) (t := ((survey n g).toFinset ×ˢ (survey n g).toFinset) ×ˢ range B)
      (by
        rw [card_product, card_product, card_range, card_range]
        exact (Nat.mul_le_mul_right B (Nat.mul_self_le_mul_self (List.toFinset_card_le _))).trans_lt many)
      fun i hi => mem_product.2 ⟨by simp [hc i (mem_range.1 hi), hc' i (mem_range.1 hi)],
        mem_range.2 (by have := Int.emod_lt_of_pos (t i) (Int.natCast_pos.2 pos); dsimp only; omega)⟩
    rw [mem_range] at hi hk
    obtain le | le := le_total (t k) (t i)
    exacts [⟨i, hi, k, hk, ne, le, same⟩, ⟨k, hk, i, hi, ne.symm, le, same.symm⟩]
  simp only [Prod.mk.injEq] at same
  obtain ⟨m, hm⟩ : ∃ m : ℕ, t i = (B * m : ℕ) + t k := by
    have residue (i : ℕ) := Int.emod_nonneg (t i) (Int.natCast_pos.2 pos).ne'
    obtain ⟨m, hm⟩ := Int.natCast_dvd.1 (Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1
      (show t i % B = t k % B by have := residue i; have := residue k; omega)))
    exact ⟨m, by rw [← hm]; omega⟩
  refine ⟨i, hi, k, hk, ne, _, zpow_smul_mem_core hg.mem (deep i hi) (t k),
    (essential_of_mem_survey hn hg (hc i hi)).smul (zpow_mem hg.mem _), -j k + j i, m, ?_⟩
  have agree := (image i hi).symm.trans ((congrArg loop same.1.2).trans (image k hk))
  simp only [← same.1.1, mul_smul, ← turns_smul_comm (zpow_mem hg.mem _)] at agree
  rw [mul_smul, ← zpow_natCast, zpow_smul_zpow, ← hm, zpow_add, mul_smul, mul_smul,
    turns_smul_comm (mul_mem (inv_mem (hφ k hk).1) (hφ i hi).1), mul_smul, agree, inv_smul_smul, zpow_neg,
    inv_smul_smul]

/-- The list of a braid has polynomial length, because it is written in polynomial time. -/
theorem length_survey_le : ∃ e, ∀ (n M : ℕ) (f : Word), OnStrands 0 n f → n + f.length ≤ M →
    (survey n (turnedPower n (steadyExponents n f) f)).length ≤ (M + 2) ^ e := by
  obtain ⟨e, le⟩ := PTime.pbound (e := enc)
    (n := fun p : ℕ × Word => (survey p.1 (turnedPower p.1 (steadyExponents p.1 p.2) p.2)).length) (by polytime)
  refine ⟨3 * e, fun n M f hf hM => (le (n, f)).trans ?_⟩
  have word := size_enc_list_le (l := f) (k := 2 * M + 1) fun ⟨i, b⟩ h => by
    have : i + 1 < n := (hf _ h).2
    have : (enc b).size ≤ 3 := by cases b; exacts [Nat.le_add_left 1 2, le_rfl]
    show (enc i).size + (enc b).size + 1 ≤ _
    rw [size_enc_nat]
    omega
  have := Nat.mul_le_mul_right (2 * M + 1 + 1) (show f.length ≤ M by omega)
  have : M * (2 * M + 1 + 1) + 2 * M + 6 ≤ (M + 2) ^ 3 := Nat.le.intro (k := M ^ 3 + 4 * M ^ 2 + 8 * M + 2) (by ring)
  rw [pow_mul]
  refine Nat.pow_le_pow_left (show (enc n).size + (enc f).size + 1 + 1 ≤ _ from ?_) _
  simp only [size_enc_nat]
  omega

/-- **If `f` has no periodic loops, then of sufficiently many braids that commute with it, two agree outside its tubes
up to full twists and a power of `f ^ B`.** -/
theorem few_symmetries : ∃ e, ∀ (n M B P : ℕ) (f : Word) (φ : ℕ → Braid), 2 ≤ n → OnStrands 0 n f →
    (∀ a, Essential n a → ∀ (t : ℤ) (q : ℕ), 0 < q → (turn n ^ t * braid f ^ q) • a ≠ a) →
    (∀ i < P, φ i ∈ Br 0 n ∧ Commute (φ i) (braid f)) → n + f.length ≤ M → 0 < B → (M + 2) ^ e * B < P →
    ∃ i < P, ∃ j < P, i ≠ j ∧ ∃ a ∈ core n (braid f), Essential n a ∧
      ∃ (t : ℤ) (m : ℕ), FixesIterates (turn n ^ t * ((φ j)⁻¹ * φ i) * braid f ^ (B * m)) (braid f) a := by
  obtain ⟨e, le⟩ := length_survey_le
  refine ⟨e + e, fun n M B P f φ hn hf moves hφ hM hB many => ?_⟩
  obtain ⟨pos, steady⟩ := steadyExponents_spec hn hf
  replace le := le n M f hf hM
  generalize steadyExponents n f = q at pos steady le
  obtain ⟨i, hi, j, hj, ne, a, deep, ha, t, m, fixed⟩ := exists_agree_on_core (φ := φ) hn (hf.turnedPower q)
    ⟨steady, fun ha => by rw [braid_turnedPower]; exact moves _ ha _ _ pos⟩
    (fun i hi => let ⟨mem, comm⟩ := hφ i hi
      ⟨mem, by
        rw [braid_turnedPower]
        exact ((commute_turn mem).symm.zpow_right _).mul_right (comm.pow_right _)⟩)
    hB ((Nat.mul_le_mul_right B (Nat.mul_self_le_mul_self le)).trans_lt (by rwa [← pow_add]))
  rw [braid_turnedPower] at deep fixed
  have central := (commute_turn (mul_mem (inv_mem (hφ j hj).1) (hφ i hi).1)).zpow_left (q.2 * (B * m : ℕ))
  rw [(((commute_turn hf.mem).zpow_left _).pow_right _).mul_pow, ← pow_mul, mul_left_comm q.1, ← zpow_natCast,
    ← zpow_mul, mul_assoc, ← central.left_comm, ← mul_assoc, ← mul_assoc, ← zpow_add] at fixed
  generalize t + _ = t, q.1 * m = m at fixed
  have comm := (((commute_turn hf.mem).zpow_left t).mul_left ((hφ j hj).2.inv_left.mul_left (hφ i hi).2)).mul_left
    ((Commute.refl _).pow_left (B * m))
  exact ⟨i, hi, j, hj, ne, a, core_turnedPower_subset hf.mem _ _ deep, ha, t, m, fun k => by
    rw [smul_smul, (comm.zpow_right k).eq, mul_smul, fixed]⟩

end BraidConjugacy
