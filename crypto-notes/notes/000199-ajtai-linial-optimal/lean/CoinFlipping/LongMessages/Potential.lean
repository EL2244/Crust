import CoinFlipping.LongMessages.Binary

/-!
# Lowering `p` and adding teams (Section 9.2)

A message is the largest one with probability `β p` and the smallest with probability `β (1 - p)`. If an increasing set
has large total influence, then lowering `p` makes it much less likely. If it has small total influence, then a team
makes progress. At the minimum of a potential neither is possible, unless one of the two sets is already small.

Here `p` moves in steps of `1 / L` where the paper differentiates, so we take `K = 2.1 / β` in place of `2 / β`.
-/

namespace CoinFlipping

open Finset Function

variable {n : ℕ} {Y : Type} [LinearOrder Y] {A B : Set (Fin n → Y)}

theorem isUpperSet_stuck (hA : IsUpperSet A) (Q : Finset (Fin n)) : IsUpperSet (stuck Q A) := by
  intro x y le hx z hz
  refine hA (fun i => ?_) (hx (fun i => if i ∈ Q then z i else x i) fun i hi => ite_eq_right hi)
  by_cases hi : i ∈ Q
  · simp [hi]
  · simpa [hi, hz i hi] using le i

variable [BoundedOrder Y]

/-- `ν'` comes from `ν` by moving a mass `δ` from the largest message to the smallest. -/
def MovesDown (δ : ℝ) (ν ν' : Law Y) : Prop := ∀ φ, ν.ex φ - ν'.ex φ = δ * (φ ⊤ - φ ⊥)

variable {δ : ℝ} {ν ν' : Law Y}

theorem MovesDown.close (h : MovesDown δ ν ν') (hδ : 0 ≤ δ) : Close δ ν ν' := fun E => by
  rw [Law.pr, Law.pr, h]
  split_ifs <;> simp [abs_of_nonneg hδ, hδ]

/-- Moving one player's mass down costs an increasing set `δ` times that player's influence. -/
theorem MovesDown.pr_sub_pr_update (h : MovesDown δ ν ν') (hA : IsUpperSet A) {μ : Fin n → Law Y} {i : Fin n}
    (hi : μ i = ν) :
    (Law.pi μ).pr (· ∈ A) - (Law.pi (update μ i ν')).pr (· ∈ A) = δ * influence (Law.pi μ) (· ∈ A) {i} := by
  classical
  rw [Law.pi_update, Law.pr_bind, Law.pr_pi_update μ i, hi, ← Law.ex_sub, Binary.influence_eq_pr_update, Law.pr_eq,
    ← Law.ex_const_mul]
  refine Law.ex_congr _ fun y => ?_
  rw [Law.pr_map, Law.pr_eq, Law.pr_eq, h]
  have mono {a b : Y} (le : a ≤ b) : update y i a ∈ A → update y i b ∈ A :=
    hA (update_le_update_iff.2 ⟨le, fun _ _ => le_rfl⟩)
  have pivotal : (∃ a, (update y i a ∈ A) ≠ (y ∈ A)) ↔ update y i ⊤ ∈ A ∧ update y i ⊥ ∉ A := by
    refine ⟨fun ⟨a, ha⟩ => ?_, fun ⟨top, bot⟩ => ?_⟩
    · have top := mono (le_top (a := y i))
      have bot := mono (bot_le (a := y i))
      rw [update_eq_self] at top bot
      by_cases hy : y ∈ A
      · exact ⟨top hy, fun h => ha (by simp [hy, mono bot_le h])⟩
      · exact ⟨mono (le_top (a := a)) (by simpa [hy] using ha), mt bot hy⟩
    · by_cases hy : y ∈ A
      exacts [⟨⊥, by simp [hy, bot]⟩, ⟨⊤, by simp [hy, top]⟩]
  simp only [pivotal]
  by_cases bot : update y i ⊥ ∈ A
  · simp [bot, mono bot_le bot]
  · simp [bot]

/-- Equation (9.1), the Margulis–Russo formula, as an inequality for a finite step. -/
theorem MovesDown.russo (h : MovesDown δ ν ν') (hδ : 0 ≤ δ) (hA : IsUpperSet A) :
    δ * (totalInfluence (ν.iid _) (· ∈ A) - n * (n * δ)) ≤ (ν.iid _).pr (· ∈ A) - (ν'.iid _).pr (· ∈ A) := by
  -- Move the players' masses one at a time. On the way, no influence changes by more than `n δ`.
  have hybrid (S : Finset (Fin n)) : δ * ∑ i ∈ S, (influence (ν.iid _) (· ∈ A) {i} - n * δ) ≤
      (ν.iid _).pr (· ∈ A) - (Law.pi fun i => if i ∈ S then ν' else ν).pr (· ∈ A) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      have step := h.pr_sub_pr_update hA (μ := fun i => if i ∈ S then ν' else ν) (ite_eq_right hi)
      have close : Close (n * δ) (ν.iid (Fin n)) (Law.pi fun i => if i ∈ S then ν' else ν) :=
        (Close.pi (e := fun _ => δ) fun j => by split_ifs; exacts [h.close hδ, .of_eq rfl hδ]).mono (by simp)
      have same : influence (ν.iid _) (· ∈ A) {i} ≤ influence _ (· ∈ A) {i} + n * δ := close.pr_le _
      have next : (fun j => if j ∈ insert i S then ν' else ν) = update (fun j => if j ∈ S then ν' else ν) i ν' :=
        funext fun j => by by_cases e : j = i <;> simp [e]
      rw [sum_insert hi, next]
      linarith [mul_le_mul_of_nonneg_left same hδ]
  simpa [totalInfluence] using hybrid univ

/-- So if lowering `p` by a tiny step `ε` costs the set at most `2ε`, its total influence is about `2 / β` at most. -/
theorem MovesDown.totalInfluence_le {β ε : ℝ} (h : MovesDown (β * ε) ν ν') (hβ : 0 < β) (hε : 0 < ε)
    (tiny : (n * β) ^ 2 * ε ≤ 1 / 10) (hA : IsUpperSet A) (slow : (ν.iid _).pr (· ∈ A) - (ν'.iid _).pr (· ∈ A) ≤ 2 * ε) :
    totalInfluence (ν.iid _) (· ∈ A) ≤ 21 / 10 / β := by
  refine (le_div_iff₀ hβ).2 (le_of_mul_le_mul_right ?_ hε)
  linarith [h.russo (by positivity) hA, mul_le_mul_of_nonneg_right tiny hε.le]

/-- The teams together have at most `s / θ` members, which is within the bound of Theorem 9.1. -/
private theorem teams_le {β η : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1) (hη : 0 < η) :
    Real.exp (200 * √(21 / 10 / β) / (η ^ 2 / 2)) / (η ^ 2 / 2) ≤ Real.exp (600 / (η ^ 2 * √β)) := by
  have root : √(21 / 10) ≤ 29 / 20 := Real.sqrt_le_iff.2 (by norm_num)
  have pos := Real.sqrt_pos.2 hβ
  have count : 2 / η ^ 2 ≤ 20 / (η ^ 2 * √β) := by
    gcongr
    exacts [by norm_num, mul_le_of_le_one_right (sq_nonneg η) (Real.sqrt_le_one.2 hβ')]
  calc _ = Real.exp (200 * (√(21 / 10) / √β) / (η ^ 2 / 2)) * (2 / η ^ 2) := by rw [Real.sqrt_div' _ hβ.le]; ring
    _ ≤ Real.exp (200 * (29 / 20 / √β) / (η ^ 2 / 2)) * Real.exp (20 / (η ^ 2 * √β)) := by
      gcongr
      linarith [Real.add_one_le_exp (20 / (η ^ 2 * √β))]
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- **The choice of `H`.** Let `A` be increasing, and let the probability of being stuck in `B` not depend on `p`. Then
for some `p`, a few players are rarely stuck in `A` or rarely stuck in `B`. -/
theorem exists_rarely_stuck {β η : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1) (hη : 0 < η) (hη' : η ≤ 1) (ν : ℝ → Law Y)
    (moves : ∀ p q, 0 ≤ q → q ≤ p → p ≤ 1 → MovesDown (β * (p - q)) (ν p) (ν q)) (hAB : Disjoint A B) (hA : IsUpperSet A)
    (hB : ∀ H p q, ((ν p).iid _).pr (· ∈ stuck H B) = ((ν q).iid _).pr (· ∈ stuck H B)) :
    ∃ (H : Finset (Fin n)) (p : ℝ), H.card ≤ Real.exp (600 / (η ^ 2 * √β)) ∧
      (((ν p).iid _).pr (· ∈ stuck H A) ≤ η ∨ ((ν p).iid _).pr (· ∈ stuck H B) ≤ η) := by
  have size := teams_le hβ hβ' hη
  set θ := η ^ 2 / 2 with hθ
  set s := Real.exp (200 * √(21 / 10 / β) / θ)
  have θ0 : 0 < θ := by positivity
  have price : 0 < s / θ := by positivity
  obtain ⟨L, hL⟩ := exists_nat_gt (10 * (n * β) ^ 2)
  have L0 : (0 : ℝ) < L := lt_of_le_of_lt (by positivity) hL
  -- Minimize the potential over `H` and `p = k / L`.
  let Φ (H : Finset (Fin n)) (p : ℝ) :=
    ((ν p).iid _).pr (· ∈ stuck H A) + ((ν p).iid _).pr (· ∈ stuck H B) - 2 * p + H.card / (s / θ)
  obtain ⟨H, k, hk, minimal⟩ : ∃ H, ∃ k ≤ L, ∀ H', ∀ k' ≤ L, Φ H (k / L) ≤ Φ H' (k' / L) :=
    let ⟨w, h⟩ := Finite.exists_min fun w : Finset (Fin n) × Fin (L + 1) => Φ w.1 (w.2.1 / L)
    ⟨w.1, w.2, w.2.is_le, fun H' k' hk' => h (H', ⟨k', by omega⟩)⟩
  have start : Φ H (k / L) ≤ -1 := (minimal ∅ L le_rfl).trans <| by
    have := (((ν 1).iid _).pr_or_of_disjoint (Set.disjoint_left.1 hAB)).ge.trans (Law.pr_le_one _ _)
    simp only [Φ, div_self L0.ne', stuck_empty, card_empty, Nat.cast_zero, zero_div]
    linarith
  have p1 : (k / L : ℝ) ≤ 1 := (div_le_one L0).2 (Nat.cast_le.2 hk)
  have A0 := ((ν (k / L)).iid _).pr_nonneg (· ∈ stuck H A)
  have B0 := ((ν (k / L)).iid _).pr_nonneg (· ∈ stuck H B)
  dsimp only [Φ] at start minimal
  refine ⟨H, k / L, ((div_le_one price).1 (by linarith)).trans size, ?_⟩
  -- Lowering `p` does not decrease the potential, so the total influence is small.
  have influence : totalInfluence ((ν (k / L)).iid _) (· ∈ stuck H A) ≤ 21 / 10 / β := by
    have p0 : (0 : ℝ) < k / L := by linarith [div_nonneg H.card.cast_nonneg price.le]
    obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; simp at p0)
    have step : (k / L - j / L : ℝ) = 1 / L := by rw [hj]; push_cast; ring
    have step0 : (0 : ℝ) < k / L - j / L := step ▸ by positivity
    refine (moves _ (j / L) (by positivity) (by linarith) p1).totalInfluence_le hβ step0 ?_ (isUpperSet_stuck hA H) ?_
    · rw [step, mul_one_div, div_le_iff₀ L0]
      linarith
    · linarith [minimal H j (by omega), hB H (k / L) (j / L)]
  -- So there is a team. Adding it does not decrease the potential either.
  obtain ⟨Q, small, leaves⟩ := exists_team_of_isUpperSet _ ((one_le_div hβ).2 (by linarith)) θ0
    (by linarith [pow_le_one₀ (n := 2) hη.le hη']) (hAB.mono (stuck_subset H A) (stuck_subset H B))
    (isUpperSet_stuck hA H) influence
  simp only [pr_canLeave, stuck_stuck] at leaves
  have cost : (Q ∪ H).card / (s / θ) ≤ θ + H.card / (s / θ) := by
    rw [div_le_iff₀ price, add_mul, div_mul_cancel₀ _ price.ne', mul_div_cancel₀ _ θ0.ne']
    exact le_trans (by exact_mod_cast card_union_le Q H) (add_le_add small le_rfl)
  by_contra! large
  linarith [minimal (Q ∪ H) k hk, mul_lt_mul'' large.1 large.2 hη.le hη.le]

end CoinFlipping
