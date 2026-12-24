import AdaptiveCoinFlipping.Attack
import AdaptiveCoinFlipping.Tilt

/-!
# Topping up suspicion

Any steering can be carried out by corrupting players, however often they speak (Section 3, and "The adversary in
Case 2"). Given the transcript, the players are honest independently, player `i` with probability
`g_i = e^(-δ - u_i)`. A message that was tilted by `ρ` divides its sender's `g_i` by `ρ`, and if that would take `u_i`
below 0, a top-up brings it back.

The paper defines `u_i = ln(L_i / m_i)`. We keep only `u_i`, which obeys `u_i ← max(u_i + ln ρ, 0)`.
-/

noncomputable section

namespace AdaptiveCoinFlipping

open Real Protocol Function
open scoped NNReal

variable {n : ℕ} {M : Type} {δ ρ : ℝ} {μ : Law M}

/-! ## One player -/

/-- The probability `g` that a player at level `u` is honest. Its suspicion is `1 - g`. -/
def honesty (δ : ℝ) (u : ℝ≥0) : ℝ := exp (-δ - u)

/-- The speaker's level after a message that was tilted by `ρ`, and after the top-up. -/
def nextLevel (u : ℝ≥0) (ρ : ℝ) : ℝ≥0 := (u + log ρ).toNNReal

theorem honesty_pos (u : ℝ≥0) : 0 < honesty δ u := exp_pos _

theorem honesty_le (u : ℝ≥0) : honesty δ u ≤ exp (-δ) := exp_le_exp.2 (sub_le_self _ u.coe_nonneg)

theorem honesty_lt_one (hδ : 0 < δ) (u : ℝ≥0) : honesty δ u < 1 :=
  (honesty_le u).trans_lt (exp_lt_one_iff.2 (neg_neg_of_pos hδ))

/-- What a corrupted speaker says, so that an onlooker sees the tilted distribution. -/
def Tilt.corruptedLaw (hδ : 0 < δ) (t : Tilt δ μ) (u : ℝ≥0) : Law M :=
  have suspicion_pos := sub_pos.2 (honesty_lt_one hδ u)
  μ.tilt (fun a => (t.ρ a - honesty δ u) / (1 - honesty δ u))
    (fun a => div_nonneg (sub_nonneg.2 ((honesty_le u).trans (t.le_ρ a))) suspicion_pos.le)
    (by rw [Law.ex_div_const, Law.ex_sub, t.ex_ρ, Law.ex_const, div_self suspicion_pos.ne'])

theorem Tilt.corruptedLaw_allowed (hδ : 0 < δ) (t : Tilt δ μ) (u : ℝ≥0) :
    (t.corruptedLaw hδ u).support ⊆ μ.support := by
  intro a
  simp only [Law.mem_support, corruptedLaw, Law.mass_tilt]
  exact left_ne_zero_of_mul

/-- The top-up. After the message, the speaker `i` is honest with probability `g / ρ`. It is spared with just the
probability that leaves it at its next level. -/
def topUp (δ : ℝ) (i : Fin n) (u : ℝ≥0) (ρ : ℝ) : Law (Finset (Fin n)) :=
  (coin (honesty δ (nextLevel u ρ) / (honesty δ u / ρ))).map fun spared => if spared then ∅ else {i}

theorem ex_topUp (hρ : 0 < ρ) (i : Fin n) (u : ℝ≥0) (φ : Finset (Fin n) → ℝ) :
    (topUp δ i u ρ).ex φ = φ {i} + honesty δ (nextLevel u ρ) / (honesty δ u / ρ) * (φ ∅ - φ {i}) := by
  have posterior_pos := div_pos (honesty_pos (δ := δ) u) hρ
  have lower : honesty δ (nextLevel u ρ) ≤ honesty δ u / ρ :=
    calc honesty δ (nextLevel u ρ) ≤ exp (-δ - (u + log ρ)) := exp_le_exp.2 (sub_le_sub_left (le_coe_toNNReal _) _)
      _ = honesty δ u / ρ := by rw [← sub_sub, exp_sub, exp_log hρ, honesty]
  rw [topUp, Law.ex_map, ex_coin (div_pos (honesty_pos _) posterior_pos).le ((div_le_one posterior_pos).2 lower)]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  ring

/-! ## The onlooker's belief -/

/-- The set of corrupted players, when each player `i` is honest independently with probability `honesty δ (u i)`. -/
def belief (δ : ℝ) (u : Fin n → ℝ≥0) : Law (Finset (Fin n)) :=
  (Law.pi fun i => coin (honesty δ (u i))).map fun honest => Finset.univ.filter fun i => !honest i

/-- Player `i` is independent of the others. -/
theorem ex_belief_update (hδ : 0 < δ) (u : Fin n → ℝ≥0) (i : Fin n) (x : ℝ≥0) (φ : Finset (Fin n) → ℝ) :
    (belief δ (update u i x)).ex φ =
      (belief δ u).ex fun C => honesty δ x * φ (C.erase i) + (1 - honesty δ x) * φ (insert i C) := by
  have coins : (fun j => coin (honesty δ (update u i x j))) =
      update (fun j => coin (honesty δ (u j))) i (coin (honesty δ x)) := comp_update (fun x => coin (honesty δ x)) u i x
  simp only [belief, coins, Law.pi_update, Law.ex_map, Law.ex_bind, ex_coin (honesty_pos x).le (honesty_lt_one hδ x).le]
  refine Law.ex_congr _ fun honest => ?_
  congr 3 <;> ext j <;> by_cases h : j = i <;> simp [h]

/-- **Bayes' rule for one message.** The message has the tilted distribution. Given the message, and after the top-up,
the players are again honest independently, and only the speaker's level has changed. -/
theorem belief_step (hδ : 0 < δ) (t : Tilt δ μ) (u : Fin n → ℝ≥0) (i : Fin n) (φ : M → Finset (Fin n) → ℝ) :
    ((belief δ u).ex fun C => (if i ∈ C then t.corruptedLaw hδ (u i) else μ).ex fun a =>
        (topUp δ i (u i) (t.ρ a)).ex fun D => φ a (D ∪ C)) =
      t.law.ex fun a => (belief δ (update u i (nextLevel (u i) (t.ρ a)))).ex (φ a) := by
  have split := ex_belief_update hδ u i (u i)
  rw [update_eq_self] at split
  rw [split, t.ex_law]
  simp only [ex_belief_update hδ, ← (belief δ u).ex_const_mul]
  rw [μ.ex_comm]
  -- Fix which of the other players are corrupted, and then the message.
  refine Law.ex_congr _ fun C => ?_
  rw [ite_eq_right (C.notMem_erase i), ite_eq_left (C.mem_insert_self i)]
  simp only [Tilt.corruptedLaw, Law.ex_tilt, ← μ.ex_const_mul, ← μ.ex_add]
  refine μ.ex_congr fun a => ?_
  have again : insert i (C.erase i) = insert i C := by ext j; by_cases h : j = i <;> simp [h]
  have := (honesty_pos (δ := δ) (u i)).ne'
  have := (sub_pos.2 (honesty_lt_one hδ (u i))).ne'
  simp only [ex_topUp (t.ρ_pos a), Finset.empty_union, ← Finset.insert_eq, Finset.insert_idem, again]
  field_simp
  ring

/-! ## The whole conversation -/

/-- The outcome and the final levels, when the levels start at `u` and every message is drawn from its tilted
distribution, so that the transcript has the paper's distribution `ν`. -/
def Steering.run (τ : Steering n M δ) : Protocol n M → (u : Fin n → ℝ≥0) → Law (Bool × (Fin n → ℝ≥0))
  | output b, u => .pure (b, u)
  | message i μ next, u =>
    (τ i μ next).law.bind fun a => τ.run (next a) (update u i (nextLevel (u i) ((τ i μ next).ρ a)))

/-- The attack that carries out a steering: speak for the corrupted players, and top up after every message. -/
def Steering.attack (hδ : 0 < δ) (τ : Steering n M δ) : (P : Protocol n M) → (u : Fin n → ℝ≥0) → Attack P
  | output b, _ => .done b
  | message i μ next, u =>
    let t := τ i μ next
    .speak (t.corruptedLaw hδ (u i)) (t.corruptedLaw_allowed hδ (u i)) fun a =>
      .corrupt (topUp δ i (u i) (t.ρ a)) (τ.attack hδ (next a) (update u i (nextLevel (u i) (t.ρ a))))

/-- **The invariant.** Suppose that at the start the players are honest independently, with the probabilities that their
levels give. Then the attack produces the steered outcome, and the same holds at the end for the final levels. -/
theorem Steering.invariant (hδ : 0 < δ) (τ : Steering n M δ) (P : Protocol n M) (u : Fin n → ℝ≥0) :
    (belief δ u).bind (τ.attack hδ P u).run = (τ.run P u).bind fun s => (belief δ s.2).map fun C => ⟨s.1, C⟩ := by
  induction P generalizing u with
  | output b => rfl
  | message i μ next ih =>
    simp only [Steering.run, Law.bind_bind, ← ih]
    exact Law.ext' fun φ => belief_step hδ (τ i μ next) u i fun a C => ((τ.attack hδ (next a) _).run C).ex φ

end AdaptiveCoinFlipping
