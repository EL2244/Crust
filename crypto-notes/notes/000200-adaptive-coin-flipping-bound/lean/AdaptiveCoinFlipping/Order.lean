import AdaptiveCoinFlipping.Statements
import AdaptiveCoinFlipping.Forcing

/-!
# The order of speakers

When every player speaks once, according to the same law, it does not matter who speaks when. The adversary can wait
until a player's turn to corrupt it, so only the position of a corrupted message counts.
-/

namespace AdaptiveCoinFlipping

open Protocol

variable {n : ℕ} {M : Type}

theorem canForceFrom_zero [Nonempty M] (P : Protocol n M) {C : Finset (Fin n)} {k : ℝ} (hC : C.card ≤ k) (b : Bool) :
    P.CanForceFrom C k b 0 := by
  induction P with
  | output c => exact (canForceFrom_output hC c).mono subset_rfl (Law.mass_nonneg _ _)
  | message i μ next ih => exact (canForceFrom_message hC (subset_refl μ.support) ih).mono subset_rfl (by simp)

theorem inSomeOrder_inTurn (μ : Law M) (f : List M → Bool) {speakers : List (Fin n)} (once : speakers.Nodup) :
    (inTurn (fun _ => μ) speakers fun messages => output (f messages)).InSomeOrder μ f speakers.toFinset := by
  induction speakers generalizing f with
  | nil => exact ⟨rfl, rfl⟩
  | cons i others ih =>
    obtain ⟨fresh, once⟩ := List.nodup_cons.1 once
    refine ⟨by simp, rfl, fun a => ?_⟩
    rw [List.toFinset_cons, Finset.erase_insert (by simpa using fresh)]
    exact ih _ once

/-- What `A` obtains in one order can be obtained in another. `C` stands for the corrupted players who have spoken. -/
theorem Protocol.InSomeOrder.canForceFrom [Nonempty M] {μ : Law M} {f : List M → Bool} {P Q : Protocol n M}
    {W W' C : Finset (Fin n)} {A : Adversary n M} {k : ℝ} {b : Bool} (hP : P.InSomeOrder μ f W)
    (hQ : Q.InSomeOrder μ f W') (same : W.card = W'.card) (spoken : Disjoint C W')
    (fewer : C.card ≤ (A.corrupted [] \ W).card) (allowed : P.Allows A) (few : A.CorruptsAtMost k) :
    Q.CanForceFrom C k b ((P.outcome A).mass b) := by
  classical
  have budget {A : Adversary n M} {C W : Finset (Fin n)} (fewer : C.card ≤ (A.corrupted [] \ W).card)
      (few : A.CorruptsAtMost k) : (C.card : ℝ) ≤ k :=
    (Nat.cast_le.2 (fewer.trans (Finset.card_le_card Finset.sdiff_subset))).trans (few [])
  induction P generalizing f Q W W' C A with
  | output c =>
    obtain ⟨rfl, rfl⟩ := hP
    cases Q with
    | output c => exact hQ.2 ▸ canForceFrom_output (budget fewer few) _
    | message j => exact absurd (Finset.card_pos.2 ⟨j, hQ.1⟩) (by simp [← same])
  | message i ν next ih =>
    obtain ⟨hi, rfl, hP⟩ := hP
    cases Q with
    | output c => exact absurd (Finset.card_pos.2 ⟨i, hi⟩) (by simp [same, hQ.1])
    | message j ν' next' =>
      obtain ⟨hj, law, hQ⟩ := hQ
      obtain rfl := law.symm
      obtain ⟨possible, allowed⟩ := allows_message.1 allowed
      -- Corrupt the speaker `j` exactly if `A` has corrupted the speaker `i`.
      let D := if i ∈ A.corrupted [] then insert j C else C
      have fresh : j ∉ C := Finset.disjoint_right.1 spoken hj
      have hD : D.card ≤ (A.corrupted [] \ W.erase i).card := by
        simp only [D]
        split_ifs with corrupted
        · rw [Finset.sdiff_erase corrupted, Finset.card_insert_of_notMem fresh,
            Finset.card_insert_of_notMem (by simp [hi])]
          omega
        · exact fewer.trans (Finset.card_le_card (Finset.sdiff_subset_sdiff subset_rfl (W.erase_subset i)))
      let p (a : M) : ℝ := if a ∈ ν.support then ((next a).outcome (A.after a)).mass b else 0
      have rest (a : M) : (next' a).CanForceFrom D k b (p a) := by
        simp only [p]
        split_ifs with ha
        · refine ih a (hP a) (hQ a) (by rw [Finset.card_erase_of_mem hi, Finset.card_erase_of_mem hj, same]) ?_
            (hD.trans (Finset.card_le_card (Finset.sdiff_subset_sdiff (A.stays_corrupted [] a) subset_rfl)))
            (allowed a ha) fun h => few (a :: h)
          have := spoken.mono_right (W'.erase_subset j)
          simp only [D]
          split_ifs
          exacts [Finset.disjoint_insert_left.2 ⟨W'.notMem_erase j, this⟩, this]
        · exact canForceFrom_zero _ (budget hD few) b
      rw [outcome_message, Law.mass_bind]
      by_cases corrupted : i ∈ A.corrupted []
      · refine (canForceFrom_message (ν := .pure (A.send [])) (budget hD few) (by simpa using possible corrupted)
          rest).mono (by simp [D, corrupted]) ?_
        simp [D, p, corrupted, possible corrupted]
      · refine (canForceFrom_message (budget hD few) (subset_refl ν.support) rest).mono (by simp [D, corrupted]) ?_
        rw [ite_self, ite_eq_right corrupted, ν.ex_eq_sum_support, ν.ex_eq_sum_support]
        exact (Finset.sum_congr rfl fun a ha => by simp [p, ha]).le

theorem order_does_not_help : OrderDoesNotHelp := by
  intro n M μ f P hP k b p
  have : Nonempty M := μ.support_nonempty.to_type
  have fixed := inSomeOrder_inTurn μ f (List.nodup_finRange n)
  rw [List.toFinset_finRange] at fixed
  constructor <;> rintro ⟨A, allowed, few, wins⟩
  · exact ((hP.canForceFrom (C := ∅) fixed rfl (by simp) (by simp) allowed few).mono subset_rfl wins).canForce
  · exact ((fixed.canForceFrom (C := ∅) hP rfl (by simp) (by simp) allowed few).mono subset_rfl wins).canForce

end AdaptiveCoinFlipping
