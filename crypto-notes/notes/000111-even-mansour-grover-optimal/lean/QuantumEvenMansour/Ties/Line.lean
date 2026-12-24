import QuantumEvenMansour.Ties.Marks
import QuantumEvenMansour.Basic.Blocks

/-! # Ties need long chains

A chain that joins the queried point to two recorded points in rounds that are far apart is long. So for a good key a walk
meets all three with weight O(η / N). -/

noncomputable section
namespace QuantumEvenMansour.Ties
open Finset Function
open Fintype (card)
open scoped BigOperators
variable {X V Key : Type} [AddCommGroup X] [Fintype V] [DecidableEq V] [Fintype Key] [Nonempty Key]

/-- The walk passes through the point `x` of round `j`, and enters the rounds `c` and `c'` at recorded points. -/
def Hits (J : ℕ → Table X) (k : ℕ → X) (x : Bool × X) (j c c' : ℕ) (s : ℕ → X) : Prop :=
  side x.1 (link k s j) = x.2 ∧ Recorded (J c) (false, s c + k c) ∧ Recorded (J c') (false, s c' + k c')

/-- Three distinct rounds that span at least `w` rounds, or have an unused round between them. -/
def Apart (w : ℕ) (used : ℕ → Prop) (j c c' : ℕ) : Prop :=
  j ≠ c ∧ j ≠ c' ∧ c ≠ c' ∧
    (min j (min c c') + w ≤ max j (max c c') + 1 ∨ ∃ i, min j (min c c') < i ∧ i < max j (max c c') ∧ ¬used i)

variable {w t L j c c' : ℕ} {η : ℝ} {used : ℕ → Prop} {J : ℕ → Table X} {x : Bool × X} {place : ℕ → V}

/-- The `w` rounds of such a chain that are nearest to `x` form a long chain. -/
theorem long_of_hits {k s : ℕ → X} (used_of_mem : ∀ i, ∀ e ∈ J i, used i) (hj : used j) (hw : 0 < w) (lt : c < c')
    (apart : Apart w used j c c') (hits : Hits J k x j c c' s)
    (follows : Follows J k (min (j + x.1.toNat) c) (max (j + x.1.toNat) c') s) {a : ℕ} (ha : a = max (min j c) (j + 1 - w)) :
    (∀ i < w, used (a + i)) ∧ Long w (fun i => J (a + i)) (fun i => k (a + i)) (j - a, x) := by
  obtain ⟨jc, jc', -, apart⟩ := apart
  have bit : x.1.toNat ≤ 1 := Bool.toNat_le _
  have span : min j c + w ≤ max j c' + 1 := by
    rcases apart with h | ⟨i, lo, hi, unused⟩
    · omega
    · exact (unused (used_of_mem i _ (follows i (by omega) (by omega)))).elim
  clear apart
  obtain ⟨z, passes, chain⟩ : ∃ z, side x.1 (link k z j) = x.2 ∧
      Follows J k (min (j + x.1.toNat) c) (max (j + x.1.toNat) (c' + 1)) z := by
    by_cases before : j < c'
    · obtain ⟨y, hy⟩ := hits.2.2
      rw [max_eq_right (by omega)] at follows ⊢
      refine ⟨_, ?_, follows.extend (v := y) hy⟩
      rw [link, update_of_ne (by omega), update_of_ne (by omega)]
      exact hits.1
    · exact ⟨s, hits.1, fun i lo hi => follows i lo (by omega)⟩
  have covers (i : ℕ) (hi : i < w) :
      link k z (a + i) ∈ J (a + i) ∨ (i = j - a ∧ if x.1 then i = 0 else i + 1 = w) := by
    by_cases inside : min (j + x.1.toNat) c ≤ a + i ∧ a + i < max (j + x.1.toNat) (c' + 1)
    · exact .inl (chain _ inside.1 inside.2)
    · right
      cases hb : x.1 <;>
        simp only [hb, Bool.toNat_false, Bool.toNat_true, Bool.false_eq_true, ite_true, ite_false] at inside ⊢ <;> omega
  have at_j : a + (j - a) = j := by omega
  refine ⟨fun i hi => ?_, show j - a < w by omega, fun i => z (a + i), ?_, covers⟩
  · rcases covers i hi with h | ⟨rfl, -⟩
    exacts [used_of_mem _ _ h, at_j.symm ▸ hj]
  · simpa only [← add_assoc, at_j, link] using passes

variable [Fintype X] {k : Key → ℕ → X} {good : Key → Prop}

/-- For a good key, the walk has all three hits with weight O(η / N). -/
theorem Safe.hits (safe : Safe w t η used J k good) (distinct : ∀ j ≤ L, ∀ i < j, place i ≠ place j) (hw : 0 < w)
    (hj : used j) (apart : Apart w used j c c') (inside : j < L ∧ c < L ∧ c' < L) :
    𝔼 K : Key, ind (good K) * mass place J (k K) L (Hits J (k K) x j c c') ≤ 4 * (3 ^ L) ^ 4 / card X * (4 * η) := by
  have weaken {F G : Key → (ℕ → X) → Prop} (h : ∀ K s, F K s → G K s) :
      𝔼 K : Key, ind (good K) * mass place J (k K) L (F K) ≤ 𝔼 K : Key, ind (good K) * mass place J (k K) L (G K) :=
    expect_le_expect fun K _ => ind_mul_le_ind_mul fun _ => mass_mono (h K)
  have hη := safe.nonneg
  wlog lt : c < c' generalizing c c'
  · have ⟨jc, jc', ne, far⟩ := apart
    exact (weaken fun _ _ h => ⟨h.1, h.2.2, h.2.1⟩).trans
      (this (c := c') (c' := c) ⟨jc', jc, ne.symm, by rwa [min_comm c' c, max_comm c' c]⟩ (by omega) (by omega))
  by_cases both : used c ∧ used c'
  swap
  · refine (weaken (G := fun _ _ => False) fun _ _ ⟨_, ⟨_, h⟩, _, h'⟩ =>
      both ⟨safe.used_of_mem _ _ h, safe.used_of_mem _ _ h'⟩).trans ?_
    simp only [mass, ind_false, zero_mul, Fintype.expect_const, mul_zero]
    positivity
  -- The marks are the recorded inputs of the rounds `c` and `c'`, and one entry at `x`.
  obtain ⟨e, at_x, agrees⟩ : ∃ e, side x.1 e = x.2 ∧ ∀ e' ∈ J j, side x.1 e' = side x.1 e → e' = e := by
    by_cases h : ∃ e ∈ J j, side x.1 e = x.2
    · obtain ⟨e, he, at_x⟩ := h
      exact ⟨e, at_x, fun e' he' => Blocks.eq_of_side (safe.bounded j).1 _ he' he⟩
    · have at_x : side x.1 (x.2, x.2) = x.2 := ite_self _
      exact ⟨_, at_x, fun e' he' same => (h ⟨e', he', same.trans at_x⟩).elim⟩
  let point : Mark X := ⟨j, x.1, {e}⟩
  let table (c : ℕ) : Mark X := ⟨c, false, J c⟩
  have one : #point.entries ≤ 1 := (card_singleton e).le
  have point_valid : point.Valid t used J :=
    ⟨by simp [point, IsMatching], one.trans safe.one_le, hj, fun d hd => mem_singleton.1 hd ▸ agrees⟩
  have table_valid {c : ℕ} (h : used c) : (table c).Valid t used J :=
    ⟨(safe.bounded c).1, (safe.bounded c).2, h, fun _ he _ he' => Blocks.eq_of_side (safe.bounded c).1 _ he' he⟩
  have hits_iff (k s : ℕ → X) : Hits J k x j c c' s ↔ point.Meets k s ∧ (table c).Meets k s ∧ (table c').Meets k s := by
    have recorded (c : ℕ) : Recorded (J c) (false, s c + k c) ↔ (table c).Meets k s :=
      recorded_iff.trans <| exists_congr fun e => and_congr_right fun _ =>
        eq_comm.trans (Mark.eq_value_iff (m := table c)).symm
    rw [Hits, recorded, recorded, ← at_x]
    exact and_congr_left fun _ => ⟨fun h => ⟨e, mem_singleton_self e, Mark.eq_value_iff.2 h⟩,
      fun ⟨d, hd, h⟩ => mem_singleton.1 hd ▸ Mark.eq_value_iff.1 h⟩
  have through : ((unif Key).pr fun K => good K ∧ ∃ s, Follows J (k K) (min (j + x.1.toNat) c) (max (j + x.1.toNat) c') s ∧
      Hits J (k K) x j c c' s) ≤ η := by
    have long {K s} := fun hits follows =>
      long_of_hits (k := k K) (s := s) (x := x) safe.used_of_mem hj hw lt apart hits follows rfl
    by_cases all : ∀ i < w, used (max (min j c) (j + 1 - w) + i)
    · exact (Law.pr_mono _ fun K ⟨hK, _, follows, hits⟩ => ⟨hK, (long hits follows).2⟩).trans (safe.long _ all _)
    · exact (Law.pr_eq_zero _ fun K ⟨_, _, follows, hits⟩ => all (long hits follows).1).trans_le hη
  have sorted {m₁ m₂ m₃ : Mark X} (v₁ : m₁.Valid t used J) (v₂ : m₂.Valid t used J) (v₃ : m₃.Valid t used J)
      (order : m₁.round < m₂.round ∧ m₂.round < m₃.round ∧ m₃.round < L ∧
        m₁.pos = min (j + x.1.toNat) c ∧ m₃.pos = max (j + x.1.toNat) c')
      (single : #m₁.entries ≤ 1 ∨ #m₂.entries ≤ 1 ∨ #m₃.entries ≤ 1)
      (same : ∀ k s, Hits J k x j c c' s ↔ MeetsAll m₁ m₂ m₃ k s) :
      𝔼 K : Key, ind (good K) * mass place J (k K) L (Hits J (k K) x j c c') ≤ 4 * (3 ^ L) ^ 4 / card X * (4 * η) := by
    obtain ⟨h₁, h₂, h₃, first, last⟩ := order
    exact (weaken fun K s => (same (k K) s).1).trans
      (safe.three_marks distinct v₁ v₂ v₃ h₁ h₂ h₃ single (by simpa only [same, first, last] using through))
  have bit : x.1.toNat ≤ 1 := Bool.toNat_le _
  obtain h | h | h : j < c ∨ (c < j ∧ j < c') ∨ c' < j := by have := apart.1; have := apart.2.1; omega
  · exact sorted point_valid (table_valid both.1) (table_valid both.2)
      (by simp only [point, table, Mark.pos, Bool.toNat_false]; omega) (.inl one) hits_iff
  · exact sorted (table_valid both.1) point_valid (table_valid both.2)
      (by simp only [point, table, Mark.pos, Bool.toNat_false]; omega) (.inr (.inl one))
      fun k s => (hits_iff k s).trans and_left_comm
  · exact sorted (table_valid both.1) (table_valid both.2) point_valid
      (by simp only [point, table, Mark.pos, Bool.toNat_false]; omega) (.inr (.inr one))
      fun k s => (hits_iff k s).trans and_rotate

end QuantumEvenMansour.Ties
