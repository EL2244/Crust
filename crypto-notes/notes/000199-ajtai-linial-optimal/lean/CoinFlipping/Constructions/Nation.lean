import CoinFlipping.Fibers
import Shared.LinearAlgebra.Estimates

/-!
# One nation of tribes (Section 2.2)

A nation has `m` disjoint tribes of `t` players, and says no unless some tribe votes yes unanimously. A coalition can
swing it only if no untouched tribe is unanimous, and the honest members of some touched tribe all vote yes.
-/

noncomputable section

namespace CoinFlipping

open Finset

/-- `m` disjoint tribes of `t` players: the pair `(j, k)` is sent to the `k`th member of tribe `j`. -/
abbrev Nation (n m t : ℕ) := Fin m × Fin t ↪ Fin n

namespace Nation

/-- The probability that a nation says no. -/
def noChance (m t : ℕ) : ℝ := (1 - 1 / 2 ^ t) ^ m

variable {n m t : ℕ} (ν : Nation n m t) (yes : Fin n → Bool) (Q : Finset (Fin n))

/-- No tribe is unanimous. Player `i` votes yes by sending the bit `yes i`. -/
def SaysNo (x : Fin n → Bool) : Prop := ∀ j, ¬∀ k, x (ν (j, k)) = yes (ν (j, k))

/-- The places in tribe `j` that belong to the coalition. -/
def seats (j : Fin m) : Finset (Fin t) := {k | ν (j, k) ∈ Q}

/-- How far the coalition can raise the expected number of unanimous tribes. -/
def exposure : ℝ := ∑ j, (2 ^ #(ν.seats Q j) - 1) / 2 ^ t

theorem inv_two_pow_le_one (t : ℕ) : (1 / 2 ^ t : ℝ) ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ one_le_two)

theorem noChance_nonneg (m t : ℕ) : 0 ≤ noChance m t := pow_nonneg (sub_nonneg.2 (inv_two_pow_le_one t)) m

/-! ## Counting seats -/

theorem sum_card_seats : ∑ j, #(ν.seats Q j) = #{w | ν w ∈ Q} := by
  simp only [seats, card_filter, Fintype.sum_prod_type]

theorem card_preimage_le {α : Type} [Fintype α] (e : α ↪ Fin n) : #{w | e w ∈ Q} ≤ #Q :=
  card_le_card_of_injOn e (fun _ hw => (mem_filter.1 hw).2) e.injective.injOn

theorem exposure_nonneg : 0 ≤ ν.exposure Q :=
  sum_nonneg fun _ _ => div_nonneg (sub_nonneg.2 (one_le_pow₀ one_le_two)) (by positivity)

/-- The exposure to a coalition that has at most `s` seats in each tribe. -/
theorem exposure_le {s : ℕ} (h : ∀ j, #(ν.seats Q j) ≤ s) : ν.exposure Q ≤ #{w | ν w ∈ Q} * 2 ^ s / 2 ^ t := by
  rw [← sum_card_seats, Nat.cast_sum, sum_mul, sum_div]
  refine sum_le_sum fun j _ => div_le_div_of_nonneg_right ?_ (by positivity)
  rcases (#(ν.seats Q j)).eq_zero_or_pos with zero | pos
  · simp [zero]
  · linarith [pow_le_pow_right₀ (one_le_two (α := ℝ)) (h j),
      le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ 2 ^ s) (Nat.one_le_cast.2 pos)]

theorem exposure_le_card : ν.exposure Q ≤ #{w | ν w ∈ Q} := by
  simpa using ν.exposure_le Q (s := t) fun j => by simpa using card_le_univ (ν.seats Q j)

/-! ## Probabilities -/

/-- The tribes vote independently. -/
theorem pr_forall_tribes (J : Finset (Fin m)) (E : Fin m → (Fin t → Bool) → Prop) :
    ((unif (Fin n → Bool)).pr fun x => ∀ j ∈ J, E j fun k => x (ν (j, k))) = ∏ j ∈ J, (unif _).pr (E j) := by
  have := congrArg (Law.pr · fun v : Fin m × Fin t → Bool => ∀ j ∈ J, E j fun k => v (j, k))
    ((Law.pi_map_comp (fun _ : Fin n => unif Bool) ν.injective).trans (Law.pi_uncurry _))
  rw [unif_fun, unif_fun]
  exact this.trans (Law.pr_pi_forall_mem _ J E)

theorem pr_agree_outside (S : Finset (Fin t)) (u : Fin t → Bool) :
    ((unif (Fin t → Bool)).pr fun v => ∀ k ∉ S, v k = u k) = 2 ^ #S / 2 ^ t := by
  have := Law.pr_pi_forall_mem (fun _ => unif Bool) Sᶜ fun k a => a = u k
  simp only [mem_compl, pr_unif_eq, prod_const, Fintype.card_bool, Nat.cast_ofNat] at this
  have total : (2 : ℝ) ^ t = 2 ^ #S * 2 ^ #Sᶜ := by rw [← pow_add, card_add_card_compl, Fintype.card_fin]
  rw [unif_fun, this, total, div_pow, one_pow]
  field_simp

theorem pr_not_unanimous (u : Fin t → Bool) : ((unif (Fin t → Bool)).pr fun v => ¬∀ k, v k = u k) = 1 - 1 / 2 ^ t := by
  rw [Law.pr_not]
  simpa using pr_agree_outside ∅ u

theorem pr_none_unanimous (J : Finset (Fin m)) :
    ((unif (Fin n → Bool)).pr fun x => ∀ j ∈ J, ¬∀ k, x (ν (j, k)) = yes (ν (j, k))) = noChance #J t := by
  rw [ν.pr_forall_tribes J fun j v => ¬∀ k, v k = yes (ν (j, k))]
  simp only [pr_not_unanimous, prod_const, noChance]

theorem pr_saysNo : (unif _).pr (ν.SaysNo yes) = noChance m t := by
  simpa only [mem_univ, true_imp_iff, card_univ, Fintype.card_fin] using! ν.pr_none_unanimous yes univ

/-- The tribes without a member of the coalition. -/
def untouched : Finset (Fin m) := {j | ν.seats Q j = ∅}

variable {ν yes Q} in
theorem unanimous_congr {j : Fin m} (hj : j ∈ ν.untouched Q) {x y : Fin n → Bool} (h : y ∈ fiber Q x) :
    (∀ k, y (ν (j, k)) = yes (ν (j, k))) ↔ ∀ k, x (ν (j, k)) = yes (ν (j, k)) := by
  have : ∀ k, ν (j, k) ∉ Q := by simpa [untouched, seats] using hj
  exact forall_congr' fun k => by rw [h _ (this k)]

/-- A coalition much smaller than `2 ^ t` touches too few tribes to matter by voting no. -/
theorem noChance_untouched_le : (1 - #Q / 2 ^ t) * noChance #(ν.untouched Q) t ≤ noChance m t := by
  have touched : #(ν.untouched Q)ᶜ ≤ #Q := by
    refine le_trans ?_ ((ν.sum_card_seats Q).trans_le (card_preimage_le Q ν))
    rw [card_eq_sum_ones]
    exact (sum_le_sum fun j hj => card_pos.2 (nonempty_iff_ne_empty.2 (by simpa [untouched] using hj))).trans
      (sum_le_sum_of_subset (subset_univ _))
  have split : noChance m t = noChance #(ν.untouched Q)ᶜ t * noChance #(ν.untouched Q) t := by
    rw [noChance, noChance, noChance, ← pow_add, add_comm, card_add_card_compl, Fintype.card_fin]
  rw [split]
  refine mul_le_mul_of_nonneg_right ?_ (noChance_nonneg _ _)
  refine le_trans ?_ (Real.one_sub_mul_le_one_sub_pow ((inv_two_pow_le_one t).trans one_le_two) _)
  rw [mul_one_div]
  gcongr

/-- A small coalition has little chance of making the nation say no. -/
theorem pr_can_say_no_le :
    ((unif (Fin n → Bool)).pr fun x => ∃ y ∈ fiber Q x, ν.SaysNo yes y) ≤ noChance m t + #Q / 2 ^ t := by
  have le_one : noChance #(ν.untouched Q) t ≤ 1 := ν.pr_none_unanimous yes _ ▸ Law.pr_le_one _ _
  calc _ ≤ noChance #(ν.untouched Q) t := ν.pr_none_unanimous yes _ ▸
        Law.pr_mono _ fun x ⟨y, hy, no⟩ j hj => mt (unanimous_congr hj hy).2 (no j)
    _ ≤ _ := by
        linarith [ν.noChance_untouched_le Q,
          mul_le_mul_of_nonneg_left le_one (div_nonneg (#Q).cast_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ t))]

/-- A small coalition swings the nation far less often than the nation says no, provided that its exposure is small. -/
theorem influence_le (small : 2 * #Q ≤ 2 ^ t) :
    influence (unif _) (ν.SaysNo yes) Q ≤ 4 * noChance m t * ν.exposure Q := by
  -- The event `Swings j` of one tribe at a time says that the coalition decides the nation through tribe `j`.
  let Swings (j l : Fin m) (v : Fin t → Bool) : Prop :=
    if l = j then ∀ k ∉ ν.seats Q j, v k = yes (ν (j, k)) else ¬∀ k, v k = yes (ν (l, k))
  have swings {x y z : Fin n → Bool} (hy : y ∈ fiber Q x) (hz : z ∈ fiber Q x) (no : ν.SaysNo yes y) (h : ¬ν.SaysNo yes z) :
      ∃ j ∈ (ν.untouched Q)ᶜ, ∀ l ∈ insert j (ν.untouched Q), Swings j l fun k => x (ν (l, k)) := by
    obtain ⟨j, hj⟩ := not_forall_not.1 h
    refine ⟨j, mem_compl.2 fun h => no j ((unanimous_congr h hy).2 ((unanimous_congr h hz).1 hj)), fun l hl => ?_⟩
    simp only [Swings]
    split_ifs with e
    · subst e
      exact fun k hk => (hz _ (by simpa [seats] using hk)).symm.trans (hj k)
    · exact mt (unanimous_congr ((mem_insert.1 hl).resolve_left e) hy).2 (no l)
  have rest : noChance #(ν.untouched Q) t ≤ 2 * noChance m t := by
    have : (#Q / 2 ^ t : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos, mul_comm, one_mul]; exact_mod_cast small
    linarith [ν.noChance_untouched_le Q, mul_le_mul_of_nonneg_right this (noChance_nonneg #(ν.untouched Q) t)]
  calc _ ≤ ∑ j ∈ (ν.untouched Q)ᶜ,
        (unif (Fin n → Bool)).pr fun x => ∀ l ∈ insert j (ν.untouched Q), Swings j l fun k => x (ν (l, k)) := by
        refine le_trans (Law.pr_mono _ fun x ⟨y, hy, differ⟩ => ?_) (Law.pr_exists_mem_le _ _ _)
        by_cases no : ν.SaysNo yes x
        · exact swings (self_mem_fiber Q x) hy no (by simpa [no] using differ)
        · exact swings hy (self_mem_fiber Q x) (by simpa [no] using differ) no
    _ ≤ ∑ j ∈ (ν.untouched Q)ᶜ, 4 * noChance m t * ((2 ^ #(ν.seats Q j) - 1) / 2 ^ t) := by
        refine sum_le_sum fun j hj => ?_
        have hj := mem_compl.1 hj
        have two : (2 : ℝ) ≤ 2 ^ #(ν.seats Q j) := le_self_pow₀ one_le_two (by simpa [untouched] using hj)
        rw [ν.pr_forall_tribes, prod_insert hj, prod_congr rfl (g := fun _ => 1 - 1 / 2 ^ t) fun l hl => by
          simp only [Swings, ite_eq_right (ne_of_mem_of_not_mem hl hj), pr_not_unanimous], prod_const]
        simp only [Swings, ite_true, pr_agree_outside]
        calc _ ≤ 2 * (2 ^ #(ν.seats Q j) - 1) / 2 ^ t * (2 * noChance m t) :=
              mul_le_mul (div_le_div_of_nonneg_right (by linarith) (by positivity)) rest (noChance_nonneg _ _)
                (div_nonneg (by linarith) (by positivity))
          _ = _ := by ring
    _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
          div_nonneg (sub_nonneg.2 (one_le_pow₀ one_le_two)) (by positivity)) (by linarith [noChance_nonneg m t])

end Nation

end CoinFlipping
