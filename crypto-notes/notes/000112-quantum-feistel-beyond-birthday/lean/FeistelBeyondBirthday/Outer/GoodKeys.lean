import FeistelBeyondBirthday.Outer.Loners

/-! # Expansion and few coincidences make a key good

Cut the network into two halves, and guess the entries of a set in the half where it reads fewer. The luck is counted in the other half.
Decryption is again a Feistel network, so we may assume that the guess is made in the first half. -/

noncomputable section
namespace FeistelBeyondBirthday
open Equiv Finset Function

namespace Outer
variable {G : Type} [AddCommGroup G] {r h : ℕ} (key : Fin r → G → G)

/-- The key that decrypts. -/
def reverse : Fin r → G → G := fun i z => -key i.rev z

theorem reverse_involutive : Involutive (reverse (G := G) (r := r)) := fun key => by funext i z; simp [reverse]

/-- The ciphertext of `x`, as a plaintext of the reversed network. -/
def mirror (x : G × G) : G × G := (network feistelRound key x).swap

theorem mirror_injective : (mirror key).Injective := Prod.swap_injective.comp (Equiv.injective _)

theorem firstRounds_reverse (x : G × G) (hr : h ≤ r) :
    firstRounds feistelRound (reverse key) h (mirror key x) = (firstRounds feistelRound key (r - h) x).swap := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [firstRounds_succ _ _ hr, Perm.mul_apply, ih (by omega), show r - h = r - (h + 1) + 1 by omega,
      firstRounds_succ _ _ (by omega : r - (h + 1) < r)]
    exact Prod.ext rfl (add_neg_cancel_right _ _)

theorem entry_reverse (hr : h < r) (x : G × G) : entry (reverse key) h (mirror key x) = entry key (r - 1 - h) x := by
  rw [entry, firstRounds_reverse key x hr.le, show r - h = r - 1 - h + 1 by omega, state_succ (by omega)]
  rfl

variable [DecidableEq G] (T : Finset (G × G))

theorem entries_reverse (hr : h < r) : entries (reverse key) (T.image (mirror key)) h = entries key T (r - 1 - h) := by
  simp only [entries, image_image, comp_def, entry_reverse key hr]

omit [DecidableEq G] in
theorem Alone.of_reverse [DecidableEq (G × G)] {i j : ℕ} {x : G × G} (sum : i + j + 1 = r)
    (alone : Alone (reverse key) (T.image (mirror key)) i (mirror key x)) : Alone key T j x := fun x' hx' ne => by
  simpa only [entry_reverse key (by omega : i < r), show r - 1 - i = j by omega] using
    alone _ (mem_image_of_mem _ hx') ((mirror_injective key).ne ne)

theorem card_loners_reverse : #(loners (reverse key) (T.image (mirror key))) ≤ #(loners key T) := by
  refine (card_le_card fun y hy => ?_).trans (card_image_le (f := mirror key))
  obtain ⟨hy, h, hr, alone, alone'⟩ := mem_loners.1 hy
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
  exact mem_image_of_mem _ (mem_loners.2
    ⟨hx, r - 2 - h, by omega, alone'.of_reverse key T (by omega), alone.of_reverse key T (by omega)⟩)

/-- The first `n` rounds include `J` with at most `m` entries, and the last `n` rounds do not include `J` with fewer. -/
def NarrowAtFirst (n J m : ℕ) : Prop :=
  J ≤ #{h ∈ range n | #(entries key T h) ≤ m} ∧ #{h ∈ range n | #(entries key T (r - 1 - h)) < m} < J

/-- Raise `m` until one of the two ends has `J` rounds with at most `m` entries. -/
theorem exists_narrowAtFirst {n J : ℕ} (hJ : 0 < J) (hn : J ≤ n) (hr : n ≤ r) :
    ∃ m, NarrowAtFirst key T n J m ∨ NarrowAtFirst (reverse key) (T.image (mirror key)) n J m := by
  let first (m : ℕ) := #{h ∈ range n | #(entries key T h) < m}
  let last (m : ℕ) := #{h ∈ range n | #(entries key T (r - 1 - h)) < m}
  have all : first (#T + 1) = n :=
    (congrArg card (filter_true_of_mem fun _ _ => Nat.lt_succ_of_le card_image_le)).trans (card_range _)
  obtain ⟨m, below, reached⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := fun m => J ≤ first m ∨ J ≤ last m)
    (by simpa [first, last] using hJ.ne') ⟨#T + 1, by omega⟩
  simp only [first, last, Nat.lt_add_one_iff, not_or, not_le] at below reached
  obtain reached | reached := reached
  · exact ⟨m, .inl ⟨reached, below.2⟩⟩
  · exact ⟨m, .inr ⟨reached.trans_eq (congrArg card (filter_congr fun h hh => by
        have := mem_range.1 hh; rw [entries_reverse key T (by omega)])),
      lt_of_eq_of_lt (congrArg card (filter_congr fun h hh => by
        have := mem_range.1 hh; rw [entries_reverse key T (by omega), show r - 1 - (r - 1 - h) = h by omega])) below.1⟩⟩

variable {key T} {D Δ : ℝ} {n J m : ℕ}

/-- Then most of the last `n` rounds have at least `m` entries. -/
theorem NarrowAtFirst.exists_wide (narrow : NarrowAtFirst key T n J m) (a w : ℕ) (hw : a + w + J ≤ n + 1) (hr : 2 * n ≤ r) :
    ∃ Q ⊆ Ico n (r - a), #Q = w ∧ ∀ h ∈ Q, m ≤ #(entries key T h) := by
  have last := narrow.2
  obtain ⟨Q, late, hQ⟩ := exists_subset_card_eq (n := w)
    (s := (Ico a n \ {h ∈ range n | #(entries key T (r - 1 - h)) < m}).image (r - 1 - ·)) (by
      rw [card_image_of_injOn fun i hi j hj e => by
        have := mem_Ico.1 (mem_sdiff.1 hi).1; have := mem_Ico.1 (mem_sdiff.1 hj).1; omega]
      exact le_trans (by rw [Nat.card_Ico]; omega) (le_card_sdiff _ _))
  have wide (h) (hh : h ∈ Q) : h ∈ Ico n (r - a) ∧ m ≤ #(entries key T h) := by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 (late hh)
    simp only [mem_sdiff, mem_Ico, mem_filter, mem_range] at hi ⊢
    omega
  exact ⟨Q, fun h hh => (wide h hh).1, hQ, fun h hh => (wide h hh).2⟩

variable [Fintype G]

/-- The rounds expand and have few coincidences. -/
def Orderly (key : Fin r → G → G) (D Δ : ℝ) (J : ℕ) : Prop := Expands key D Δ J ∧ FewCoincidences key Δ J (J * D)

/-- The guess is made in the first `n` rounds. It leaves few plaintexts, and these have few merging entries later on. -/
theorem NarrowAtFirst.bounds (narrow : NarrowAtFirst key T n J m) (orderly : Orderly key D Δ J) (hΔ : 0 ≤ Δ) (hJ : 0 < J)
    (hn : J ≤ n) (hr : 2 * n ≤ r) (hT : T.Nonempty) (hD : #T ≤ D) :
    0 < m ∧ #T ≤ Δ * m ∧ ∑ h ∈ Ico n r, #(merging key T h) ≤ 4 * (J * m) := by
  obtain ⟨P, early, hP⟩ := exists_subset_card_eq narrow.1
  obtain ⟨Q, -, hQ, wide⟩ := narrow.exists_wide 0 1 (by omega) hr
  have short (h) (hh : h ∈ P) := (mem_filter.1 (early hh)).2
  obtain ⟨p, hp⟩ := card_pos.1 (hJ.trans_eq hP.symm)
  obtain ⟨q, hq⟩ := card_pos.1 (one_pos.trans_eq hQ.symm)
  have pos : 0 < m := (hT.image _).card_pos.trans_le (short p hp)
  have small : m ≤ D := (Nat.cast_le.2 ((wide q hq).trans card_image_le)).trans hD
  exact ⟨pos, orderly.1 m P T pos small (early.trans ((filter_subset _ _).trans (range_subset_range.2 (by omega)))) hP short,
    sum_merging_le orderly.1 orderly.2 hΔ hJ hT pos small (by omega) (early.trans (filter_subset _ _)) hP short⟩

/-- If everybody collided in every round, then all entries would be merging, and there would be too many of them. -/
theorem NarrowAtFirst.exists_alone (narrow : NarrowAtFirst key T (5 * J + 1) J m) (orderly : Orderly key D Δ J) (hΔ : 0 ≤ Δ)
    (hJ : 0 < J) (hr : 10 * J + 2 ≤ r) (hT : T.Nonempty) (hD : #T ≤ D) : ∃ x ∈ T, ∃ h < r, Alone key T h x := by
  by_contra! none
  obtain ⟨pos, -, merge⟩ := narrow.bounds orderly hΔ hJ (by omega) (by omega) hT hD
  obtain ⟨Q, late, hQ, wide⟩ := narrow.exists_wide 1 (4 * J + 1) (by omega) (by omega)
  have all (h) (hh : h ∈ Q) : m ≤ #(merging key T h) := by
    have := mem_Ico.1 (late hh)
    classical
    exact (wide h hh).trans (card_le_card (image_subset_image fun x hx => mem_filter.2 ⟨hx, none x hx (h + 1) (by omega)⟩))
  have total := (card_nsmul_le_sum Q _ m all).trans (sum_le_sum_of_subset (late.trans (Ico_subset_Ico_right (r.sub_le 1))))
  rw [hQ, smul_eq_mul] at total
  linarith

/-- With longer halves, many members are alone in two rounds in a row. -/
theorem NarrowAtFirst.card_le (narrow : NarrowAtFirst key T (9 * J + 2) J m) (orderly : Orderly key D Δ J) (hΔ : 0 ≤ Δ)
    (hJ : 0 < J) (hr : 18 * J + 4 ≤ r) (hT : T.Nonempty) (hD : #T ≤ D) : #T ≤ Δ * r * #(loners key T) := by
  obtain ⟨-, few, merge⟩ := narrow.bounds orderly hΔ hJ (by omega) (by omega) hT hD
  obtain ⟨Q, late, hQ, wide⟩ := narrow.exists_wide 2 (8 * J + 1) (by omega) (by omega)
  have many : m ≤ r * #(loners key T) := (le_card_loners merge late hQ wide).trans (Nat.mul_le_mul_right _ (by omega))
  refine few.trans ?_
  rw [mul_assoc]; gcongr; exact_mod_cast many

/-- **A key is good** if it is orderly both forwards and backwards, and has `10 J + 2` rounds. -/
theorem isGoodKey_of_orderly (forwards : Orderly key D Δ J) (backwards : Orderly (reverse key) D Δ J) (hΔ : 0 ≤ Δ) (hJ : 0 < J)
    (hr : 10 * J + 2 ≤ r) : IsGoodKey D key := by
  intro T hT hD
  obtain ⟨m, narrow | narrow⟩ := exists_narrowAtFirst key T (n := 5 * J + 1) hJ (by omega) (by omega)
  · exact narrow.exists_alone forwards hΔ hJ hr hT hD
  · obtain ⟨y, hy, h, hh, alone⟩ := narrow.exists_alone backwards hΔ hJ hr (hT.image (mirror key))
      (by rwa [card_image_of_injective T (mirror_injective key)])
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    exact ⟨x, hx, r - 1 - h, by omega, alone.of_reverse key T (by omega)⟩

/-- With `18 J + 4` rounds, it can be peeled in few phases. -/
theorem peels_of_orderly (forwards : Orderly key D Δ J) (backwards : Orderly (reverse key) D Δ J) (hΔ : 0 ≤ Δ) (hJ : 0 < J)
    (hr : 18 * J + 4 ≤ r) : Peels key D (Δ * r) := by
  intro T hD
  obtain rfl | hT := T.eq_empty_or_nonempty
  · rw [card_empty, Nat.cast_zero]; positivity
  obtain ⟨m, narrow | narrow⟩ := exists_narrowAtFirst key T (n := 9 * J + 2) hJ (by omega) (by omega)
  · exact narrow.card_le forwards hΔ hJ hr hT hD
  · have size := card_image_of_injective T (mirror_injective key)
    have := narrow.card_le backwards hΔ hJ hr (hT.image (mirror key)) (size ▸ hD)
    rw [size] at this
    exact this.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (card_loners_reverse key T)) (by positivity))

end Outer

end FeistelBeyondBirthday
