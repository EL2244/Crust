import FeistelBeyondBirthday.Networks
import Shared.Probability.Part
import Shared.Probability.Concentration.Chernoff

/-! # Few plaintexts share two entries (Lemma 11.2)

Exactly `B` plaintexts read a given entry. On average one of them reads a given entry of a later round. Each entry of the table just
before that round sends at most one plaintext there, independently of the other entries, so Chernoff's bound applies. -/

noncomputable section
namespace FeistelBeyondBirthday.ListRecovery
open Equiv Finset Function

/-- At most `Ξ` plaintexts read any two given entries in different rounds. Here `z x h` is the entry that `x` reads in round `h`. -/
def FewShareTwo {V G : Type} [Fintype V] [DecidableEq G] (z : V → ℕ → G) (r Ξ : ℕ) : Prop :=
  ∀ h < r, ∀ h' < r, h ≠ h' → ∀ y y', #{x | z x h = y ∧ z x h' = y'} ≤ Ξ

variable {G : Type} [AddCommGroup G] {r Ξ : ℕ}

/-- The entries that a plaintext reads, round by round. -/
def path (key : Fin r → G → G) (x : G × G) (h : ℕ) : G := entry key h x

variable [Fintype G]

/-- A uniform plaintext reads a uniform entry. -/
theorem pr_path_mem (key : Fin r → G → G) (h : ℕ) (L : Finset G) :
    ((unif (G × G)).pr fun x => path key x h ∈ L) = #L / Fintype.card G :=
  ((pr_unif_equiv (firstRounds feistelRound key h) fun p => p.2 ∈ L).trans (pr_unif_snd (· ∈ L))).trans (pr_unif_mem L)

variable [DecidableEq G]

/-- One random round rarely sends many of `B` given blocks to the same entry. -/
theorem pr_many_arrive_le (X : G × G → Prop) [DecidablePred X] (hX : (unif _).pr X = 1 / Fintype.card G) (y : G) (hΞ : 6 ≤ Ξ) :
    ((unif (G → G)).pr fun f => Ξ < #{p | X p ∧ p.1 + f p.2 = y}) ≤ (1 / 2) ^ Ξ := by
  have mean : ∑ u : G, ((unif G).pr fun v => X (y - v, u)) = 1 := by
    have (u : G) := pr_unif_equiv (Equiv.subLeft y) fun v => X (v, u)
    simp only [subLeft_apply] at this
    rw [← unif_prod_unif, Law.pr_prod'] at hX
    simp only [this]
    rw [sum_eq_card_mul_ex_unif, hX, mul_one_div_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  have chernoff := (Law.subPoisson_count (fun _ : G => unif G) univ fun u v => X (y - v, u)).six_times (t := Ξ)
    (by rw [mean, mul_one]; exact_mod_cast hΞ) Ξ.cast_nonneg
  rw [← unif_pi, Real.rpow_neg zero_le_two, Real.rpow_natCast, ← inv_pow, ← one_div] at chernoff
  refine (Law.pr_mono _ fun f many => Nat.cast_le.2 (many.le.trans (card_le_card_of_injOn Prod.snd ?_ ?_))).trans chernoff
  · intro p hp
    obtain ⟨hp, rfl⟩ := (mem_filter.1 hp).2
    simpa using hp
  · intro p hp p' hp' e
    have same := (mem_filter.1 hp).2.2.trans (mem_filter.1 hp').2.2.symm
    exact Prod.ext (by simpa [e] using same) e

theorem pr_many_share_le {h h' : ℕ} (lt : h < h') (hr : h' < r) (y y' : G) (hΞ : 6 ≤ Ξ) :
    ((unif (Fin r → G → G)).pr fun key => Ξ < #{x | path key x h = y ∧ path key x h' = y'}) ≤ (1 / 2) ^ Ξ := by
  obtain ⟨j, rfl⟩ : ∃ j, h' = j + 1 := ⟨h' - 1, by omega⟩
  have hj : j < r := by omega
  refine (isPart_update (⟨j, hj⟩ : Fin r)).pr_le fun key => ?_
  let π := firstRounds feistelRound key j
  have density : ((unif _).pr fun p => path key (π.symm p) h = y) = 1 / Fintype.card G := by
    rw [pr_unif_equiv π.symm fun x => path key x h = y]
    simpa using pr_path_mem key h {y}
  refine (Law.pr_mono _ fun f many => many.trans_le (card_le_card_of_injOn π (fun x hx => ?_) π.injective.injOn)).trans
    (pr_many_arrive_le _ density y' hΞ)
  have before {i} (hi : i ≤ j) : firstRounds feistelRound (update key ⟨j, hj⟩ f) i = firstRounds feistelRound key i :=
    firstRounds_congr _ fun a ha => update_of_ne (Fin.ne_of_val_ne (ha.trans_le hi).ne) _ _
  have hx := (mem_filter.1 hx).2
  simp only [path, entry, firstRounds_succ _ _ hj, before le_rfl, before (Nat.le_of_lt_succ lt), update_self] at hx
  exact mem_filter.2 ⟨mem_univ _, by rw [symm_apply_apply]; exact hx⟩

/-- **Under almost every key, few plaintexts share two entries.** -/
theorem pr_not_fewShareTwo_le (hΞ : 6 ≤ Ξ) :
    ((unif (Fin r → G → G)).pr fun key => ¬FewShareTwo (path key) r Ξ) ≤ (r * Fintype.card G) ^ 2 * (1 / 2) ^ Ξ := by
  refine ((Law.pr_mono _ fun key fails => ?_).trans (Law.pr_exists_le_card_mul_const _ (p := (1 / 2) ^ Ξ)
    (E := fun (a : (Fin r × G) × Fin r × G) key =>
      a.1.1 < a.2.1 ∧ Ξ < #{x | path key x a.1.1 = a.1.2 ∧ path key x a.2.1 = a.2.2}) fun a => ?_)).trans_eq (by simp [sq])
  · simp only [FewShareTwo, not_forall, not_le] at fails
    obtain ⟨h, hr, h', hr', ne, y, y', many⟩ := fails
    obtain lt | lt := Nat.lt_or_gt_of_ne ne
    · exact ⟨((⟨h, hr⟩, y), ⟨h', hr'⟩, y'), lt, many⟩
    · exact ⟨((⟨h', hr'⟩, y'), ⟨h, hr⟩, y), lt, by simpa only [and_comm] using many⟩
  · by_cases lt : a.1.1 < a.2.1
    · exact (Law.pr_mono _ fun _ => And.right).trans (pr_many_share_le lt a.2.1.2 _ _ hΞ)
    · exact (Law.pr_eq_zero _ fun _ h => lt h.1).trans_le (by positivity)

end FeistelBeyondBirthday.ListRecovery
