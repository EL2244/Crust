import ApproximateObfuscation.Pseudorandom.Generator.Search

/-!
# A hybrid argument whose hybrids cannot be sampled

A list has independent entries. The entry at position `p` is made from a sample `w`, in a real or in an ideal form, and on an
event `good p w` the two forms are hard to tell apart. We would like to replace all the good entries by ideal ones. A circuit can
do this one position at a time, with the other entries wired in. A machine cannot, since it does not recognize the good samples.

As in Håstad, Impagliazzo, Levin and Luby, the machine fixes the entries one by one, and searches for those that keep the test's
acceptance high. It does not know how many entries should be ideal, so it keeps one partial list for every such number.
-/

noncomputable section

namespace ApproximateObfuscation.Generator

open Complexity Cryptography Finset Function

section OneLength
variable {I W V : Type} [Fintype I] [DecidableEq I] {t : ℕ} (rank : I ≃ Fin t)

/-- The number of marked positions among the first `j`. -/
def marked (j : ℕ) (mark : I → Bool) : ℕ := #{p | (rank p).val < j ∧ mark p = true}

theorem marked_succ {mark mark' : I → Bool} (p : I) (same : ∀ q ≠ p, mark' q = mark q) :
    marked rank (rank p + 1) mark' = marked rank (rank p) mark + (mark' p).toNat := by
  simp only [marked, card_filter, ← sum_erase_add _ _ (mem_univ p), lt_irrefl, false_and, ite_false, add_zero]
  refine congrArg₂ (· + ·) (sum_congr rfl fun q hq => ?_) (by cases mark' p <;> simp)
  have other : (rank q).val ≠ rank p := fun h => ne_of_mem_erase hq (rank.injective (Fin.ext h))
  simp only [same q (ne_of_mem_erase hq), show (rank q).val < rank p + 1 ↔ (rank q).val < rank p by omega]

/-- A potential that depends on the number of good samples so far, and that loses little at each position. -/
theorem potential_le (ω : Law W) (good : I → W → Bool) (U : ℕ → ℕ → ℝ) {η : ℝ}
    (step : ∀ p c, U (rank p) c ≤ (ω.ex fun w => U (rank p + 1) (c + (good p w).toNat)) + η) :
    U 0 0 ≤ ((ω.iid I).ex fun w => U t #{p | good p (w p) = true}) + t * η := by
  suffices ∀ j ≤ t, U 0 0 ≤ ((ω.iid I).ex fun w => U j (marked rank j fun p => good p (w p))) + j * η by
    simpa [marked] using this t le_rfl
  intro j hj
  induction j with
  | zero => simp [marked]
  | succ j ih =>
    obtain ⟨p, rfl⟩ : ∃ p, (rank p).val = j := ⟨rank.symm ⟨j, hj⟩, by simp⟩
    have count (w : I → W) (x : W) := marked_succ rank (mark := fun q => good q (w q))
      (mark' := fun q => good q (update w p x q)) p fun q hq => by rw [update_of_ne hq]
    have mean := (ω.iid I).ex_mono fun w => step p (marked rank (rank p) fun q => good q (w q))
    rw [Law.ex_add, Law.ex_const] at mean
    rw [Law.ex_pi_update _ p]
    simp only [count, update_self]
    push_cast
    linarith [ih (by omega)]

variable (entry : I → W × Bool → Law V) (ω : Law W) (T : (I → V) → Law F2)

/-- The law of an entry after `j` stages. At the first `j` positions the state `s` fixes the sample, and says whether the entry is
ideal. The other entries are real, with new samples. -/
def partialEntry (j : ℕ) (s : I → W × Bool) (p : I) : Law V :=
  if (rank p).val < j then entry p (s p) else ω.bind fun w => entry p (w, false)

/-- The test for the class `c` rejects unless at least `c` of the fixed entries are ideal. -/
def classTest (j c : ℕ) (s : I → W × Bool) : Law F2 :=
  if c ≤ marked rank j fun p => (s p).2 then (Law.pi (partialEntry rank entry ω j s)).bind T else .pure 0

/-- The same test, with a given entry `v` at the next position `p`. -/
def entryTest (p : I) (c : ℕ) (s : I → W × Bool) (v : V) : Law F2 :=
  classTest rank entry ω (fun list => T (update list p v)) (rank p) c s

/-- Testing one more entry is the same as fixing it. -/
theorem entryTest_le (p : I) {c c' : ℕ} (s : I → W × Bool) (x : W × Bool) (hc : c' ≤ c + x.2.toNat) :
    (entry p x).ex (value (entryTest rank entry ω T p c s)) ≤
      value (classTest rank entry ω T (rank p + 1) c') (update s p x) := by
  have count := marked_succ rank (mark := fun q => (s q).2) (mark' := fun q => (update s p x q).2) p
    fun q hq => by rw [update_of_ne hq]
  have laws : partialEntry rank entry ω (rank p + 1) (update s p x) =
      update (partialEntry rank entry ω (rank p) s) p (entry p x) := by
    funext q
    by_cases hq : q = p
    · simp [hq, partialEntry]
    have other : (rank q).val ≠ rank p := fun h => hq (rank.injective (Fin.ext h))
    simp only [partialEntry, update_of_ne hq, show (rank q).val < rank p + 1 ↔ (rank q).val < rank p by omega]
  by_cases enough : c ≤ marked rank (rank p) fun q => (s q).2
  · unfold value entryTest classTest
    rw [ite_eq_left (by rw [count, update_self]; omega), laws, Law.pi_update]
    simp only [ite_eq_left enough]
    exact (Law.ex_comm _ _ _).le
  · exact Law.ex_le_const _ fun v => le_trans (by simp [value, entryTest, classTest, enough, Law.pr_pure]) (value_nonneg _ _)

/-- Testing one more real entry changes nothing. -/
theorem entryTest_real (p : I) (c : ℕ) (s : I → W × Bool) :
    (ω.bind fun w => entry p (w, false)).ex (value (entryTest rank entry ω T p c s)) =
      value (classTest rank entry ω T (rank p) c) s := by
  unfold value entryTest classTest
  split_ifs
  · rw [Law.pr_bind, Law.ex_pi_update _ p, partialEntry, ite_eq_right (lt_irrefl _)]
    exact Law.ex_comm _ _ _
  · exact Law.ex_const _ _

end OneLength

/-- **Replacement.** From a test `T` of lists one gets polynomially many tests of single entries. Suppose that none of them
notices the replacement of good entries, and that `T` accepts with probability at most `θ` whenever `enough` entries are ideal.
Then it accepts the real list not much more often. -/
theorem exists_entryTests {α : Type} {e : α → Tree} {I W V : α → Type} [∀ a, Coded (I a)] [∀ a, Fintype (I a)]
    [∀ a, Coded (W a)] [∀ a, Coded (V a)] (entry : ∀ a, I a → W a × Bool → Law (V a)) (ω : ∀ a, Law (W a))
    (T : ∀ a, (I a → V a) → Law F2) {M : α → ℕ} (hM : PTime e M) (pos : ∀ a, 0 < M a) (hI : Listed e I) (hW : Bounded e W)
    (hω : PSample e ω) (hentry : PSample (ext (ext e I) fun p => W p.1 × Bool) fun p => entry p.1.1 p.1.2 p.2)
    (hT : PSample (ext e fun a => I a → V a) fun p => T p.1 p.2) :
    ∃ D : ∀ a, I a × Fin (Fintype.card (I a) + 1) → V a → Law F2,
      (PSample (ext (ext e fun a => I a × Fin (Fintype.card (I a) + 1)) fun p => V p.1) fun p => D p.1.1 p.1.2 p.2) ∧
      ∀ a (good : I a → W a → Bool) (enough : ℕ) (η θ : ℝ), 0 ≤ θ →
        (∀ j, gap (D a j) ((ω a).bind fun w => entry a j.1 (w, false)) ((ω a).bind fun w => entry a j.1 (w, good j.1 w)) ≤ η) →
        (∀ s : I a → W a × Bool, enough ≤ #{p | (s p).2 = true} → (Law.pi fun p => entry a p (s p)).ex (value (T a)) ≤ θ) →
        (Law.pi fun p => (ω a).bind fun w => entry a p (w, false)).ex (value (T a)) ≤
          θ + (((ω a).iid (I a)).pr fun w => #{p | good p (w p) = true} < enough) + Fintype.card (I a) * (η + 12 / M a) := by
  classical
  obtain ⟨rank, hrank, hinverse⟩ := hI.exists_equivFin
  obtain ⟨w₀, hw₀, -⟩ := hω.exists_ptime
  replace hrank := hrank.unlam
  replace hinverse := hinverse.unlam
  obtain ⟨kept, hkept, search⟩ := exists_search (e := e) (S := fun a => I a → W a × Bool)
    (C := fun a => Fin (Fintype.card (I a) + 1)) (start := fun a _ => (w₀ a, false))
    (fun a j s x => update s ((rank a).symm j) x) (fun a j c => classTest (rank a) (entry a) (ω a) (T a) (j + 1) c)
    (by ptime) hM pos (by ptime) hω (by ptime) (by ptime) (by ptime) (by unfold classTest partialEntry marked; ptime)
  refine ⟨fun a j v => (kept a (rank a j.1) j.2).bind fun s => entryTest (rank a) (entry a) (ω a) (T a) j.1 j.2 s v,
    by unfold entryTest classTest partialEntry marked; ptime, fun a good enough η θ nonneg unnoticed ideal => ?_⟩
  -- The potential is the value of the state that is kept for the number `c` of good samples so far.
  let cap (c : ℕ) : Fin (Fintype.card (I a) + 1) := ⟨min c (Fintype.card (I a)), by omega⟩
  let U (j c : ℕ) : ℝ := (kept a j (cap c)).ex (value (classTest (rank a) (entry a) (ω a) (T a) j (cap c)))
  have first : (Law.pi fun p => (ω a).bind fun w => entry a p (w, false)).ex (value (T a)) ≤ U 0 0 :=
    Law.const_le_ex _ fun s => by
      unfold value classTest partialEntry
      simp [cap]
  have step (p : I a) (c : ℕ) :
      U (rank a p) c ≤ ((ω a).ex fun w => U (rank a p + 1) (c + (good p w).toNat)) + (η + 12 / M a) := by
    have replaced := (gap_bind ..).symm.trans_le (unnoticed (p, cap c))
    have fixed := (kept a (rank a p) (cap c)).ex_mono fun s => (ω a).ex_mono fun w =>
      entryTest_le (rank a) (entry a) (ω a) (T a) p (c := cap c) (c' := cap (c + (good p w).toNat)) s (w, good p w)
        (by simp only [cap]; omega)
    have found := search a (rank a p) (cap c) (good p) fun b => cap (c + b.toNat)
    have real := (kept a (rank a p) (cap c)).ex_congr (entryTest_real (rank a) (entry a) (ω a) (T a) p (cap c))
    simp only [gap_eq, Law.ex_sub, Law.ex_bind, Equiv.symm_apply_apply] at replaced found real
    linarith
  have last := ((ω a).iid (I a)).ex_le_add_pr (φ := fun w => U (Fintype.card (I a)) #{p | good p (w p) = true})
    (bad := fun w => #{p | good p (w p) = true} < enough) nonneg (fun _ => Law.ex_le_const _ (value_le_one _))
    fun w many => Law.ex_le_const _ fun s => by
      have few := card_le_univ ({p | good p (w p) = true} : Finset (I a))
      unfold value classTest partialEntry marked
      simp only [Fin.is_lt, true_and, ite_true]
      split_ifs with h
      · exact ideal s (by simp only [cap] at h; omega)
      · simpa [Law.pr_pure] using nonneg
  linarith [potential_le (rank a) (ω a) good U step]

end ApproximateObfuscation.Generator
