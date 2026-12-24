import WalkingOut.Definitions.Secrets
import WalkingOut.Codes.Moves
import WalkingOut.Runs.Conversation
import WalkingOut.Runs.Plans

/-!
# A relay leaves no trace (Section 8.1)

A relayed request has passed through Alice's hands. But it is a masked copy of the next stair if `a = 1`, and of the
base code if `a = 0`, and the mask that separates it from that code is as uniform as if Bob had drawn it alone. So,
given `a`, the transcript shows nothing of his strategy but the level at which the run ends. No assumption is needed for
this.
-/

noncomputable section
namespace WalkingOut.Security
open scoped RightActions

variable {F : Type} [Field F] {n k : ℕ}

/-! ## Ideal runs -/

variable (F n k) in
/-- The coins `ω` of an ideal run: the matrix of a base code, the masks on the requests, and Alice's masks. -/
abbrev Omega : Type := Matrix (Fin k) (Fin (n - k)) F × (Fin (k + 1) → Mask F n) × AliceMasks F n k

/-- The code under request `t`, in a run of level `ℓ`. -/
def requested [Fact (k ≤ n)] (A : Matrix (Fin k) (Fin (n - k)) F) (ℓ t : ℕ) : Code F n k :=
  if t ≤ ℓ then stair A t else baseCode A

/-- At level 0, it is always the base code. -/
@[simp] theorem requested_zero [Fact (k ≤ n)] (A : Matrix (Fin k) (Fin (n - k)) F) (t : ℕ) :
    requested A 0 t = baseCode A := by
  simp +contextual [requested]

/-- The transcript `V^a_ℓ(ω)`. The requests are the masked stairs `x_0, ..., x_ℓ` followed by masked copies of `x_0`,
and Alice answers with the bit `a`. Nothing in it is relayed. -/
def idealView [Fact (k ≤ n)] (a : Bool) (ℓ : ℕ) : Omega F n k → CodeTranscript F n k
  | (A, g, h) => (baseCode A, fun t =>
    let y := requested A ℓ t <• g t
    (y, fun u => (if a then y <• move u else baseCode A) <• h t u))

/-- The secret choices of a run: Alice's bit, Bob's plan and the coin of Dummy. -/
abbrev Choices (k : ℕ) : Type := Bool × BobPlan k × Bool

/-- Alice's bit. -/
abbrev Choices.a (c : Choices k) : Bool := c.1

/-- The level at which the run ends. -/
def Choices.level : Choices k → ℕ
  | (a, plan, _) => plan.strategy.level k a

/-- Bob's guess, if the test of Read would give `z`. In an ideal run `z = a`. -/
def Choices.guess (z : Bool) : Choices k → Bool
  | (_, plan, coin) => plan.strategy.guess (if plan.strategy = .dummy then coin else z)

/-- Bob uses the test only at the bottom. -/
theorem Choices.guess_congr (c : Choices k) {z z' : Bool} (same : c.level = k → z = z') : c.guess z = c.guess z' := by
  obtain ⟨a, plan, coin⟩ := c
  simp only [guess, level] at same ⊢
  generalize plan.strategy = s at same ⊢
  cases s <;> simp_all [Strategy.guess, Strategy.level]

/-! ## The effective masks -/

/-- Bob relays in one round at most, and never in the first. -/
theorem relay_round {plan : BobPlan k} {t : Fin (k + 1)} (relays : plan.strategy = .relay t) :
    t.val ≠ 0 ∧ plan.strategy ≠ .relay (before t) := by
  have listed : Strategy.relay t ∈ stopsAndRelays k := by simpa [relays] using plan.strategy_mem
  have := mem_stopsAndRelays listed
  grind [before]

/-- The effective masks of equation (8.1), as members of the group of masks. -/
def requestMasks : Bool × AliceMasks F n k → BobCoins F n k → Fin (k + 1) → Mask F n
  | (a, h), (A, plan, g, _), t =>
    let alices := h (before t) (correctIndex A (before t) (g (before t)))
    if plan.strategy = .relay t then (if a then g (before t) * alices else alices) * g t else g t

theorem effectiveMask_eq (alice : Bool × AliceMasks F n k) (bob : BobCoins F n k) :
    effectiveMask alice bob = fun t => (requestMasks alice bob t).matrix := by
  funext t
  simp only [effectiveMask, requestMasks]
  split_ifs <;> simp only [SearchToDecision.MonomialMap.matrix_mul]

/-- The `ω` and the choices of a real run. The effective masks take the place of Bob's own. -/
def effective : (Bool × AliceMasks F n k) × BobCoins F n k → Omega F n k × Choices k
  | ((a, h), (A, plan, g, coin)) => ((A, requestMasks (a, h) (A, plan, g, coin), h), (a, plan, coin))

/-- Bob's masks can be recovered from the effective ones. The mask on a relayed request is multiplied by a factor that
depends only on the mask before it, which is unchanged. -/
theorem requestMasks_injective (alice : Bool × AliceMasks F n k) (A plan coin) :
    Function.Injective fun g => requestMasks alice (A, plan, g, coin) := by
  intro g g' same
  have not_relayed {t : Fin (k + 1)} (own : plan.strategy ≠ .relay t) : g t = g' t := by
    simpa only [requestMasks, ite_eq_right own] using congrFun same t
  funext t
  by_cases relays : plan.strategy = .relay t
  · simpa only [requestMasks, ite_eq_left relays, not_relayed (relay_round relays).2, mul_right_inj] using congrFun same t
  · exact not_relayed relays

/-- **Lemma 8.2, the masks.** In a real run, `ω` is uniform and independent of the choices. -/
theorem effective_masks_are_uniform [Finite F] : law effective = unif (Omega F n k × Choices k) := by
  refine law_bijective ⟨?_, ?_⟩
  · rintro ⟨⟨a, h⟩, A, plan, g, coin⟩ ⟨⟨a', h'⟩, A', plan', g', coin'⟩ same
    simp only [effective, Prod.mk.injEq] at same
    obtain ⟨⟨rfl, masks, rfl⟩, rfl, rfl, rfl⟩ := same
    rw [requestMasks_injective (a, h) A plan coin masks]
  · rintro ⟨⟨A, masks, h⟩, a, plan, coin⟩
    obtain ⟨g, rfl⟩ := Finite.surjective_of_injective (requestMasks_injective (a, h) A plan coin) masks
    exact ⟨((a, h), A, plan, g, coin), rfl⟩

/-! ## The transcript and the guess -/

variable [Fact (k < n)]

/-- Outside the round of a relay, Bob sends what the level says. -/
theorem sends_eq_requested (A : Matrix (Fin k) (Fin (n - k)) F) (relayed : Code F n k) (a : Bool) {s : Strategy}
    {t : Fin (k + 1)} (own : s ≠ .relay t) :
    s.sends t (stair A t) relayed (baseCode A) = requested A (s.level k a) t := by
  cases s <;> grind [Strategy.sends, requested, Strategy.level]

/-- **Lemma 8.2, the transcript.** The transcript of a real run is `V^a_ℓ(ω)`. -/
theorem transcript_of_a_real_run (coins : (Bool × AliceMasks F n k) × BobCoins F n k) :
    ((onCodes F n k).play coins.1 coins.2).view =
      idealView (effective coins).2.a (effective coins).2.level (effective coins).1 := by
  obtain ⟨⟨a, h⟩, A, plan, g, coin⟩ := coins
  let y (t : Fin (k + 1)) : Code F n k :=
    requested A (plan.strategy.level k a) t <• requestMasks (a, h) (A, plan, g, coin) t
  have own_request {t : Fin (k + 1)} (own : plan.strategy ≠ .relay t) (answers) :
      (onCodes F n k).request t ((A, plan, g, coin), answers) = y t := by
    simp only [onCodes, y, requestMasks, ite_eq_right own, sends_eq_requested A _ a own]
  refine (onCodes F n k).view_eq _ _ y (fun t first => own_request (fun relays => (relay_round relays).1 first) _)
    fun t later => ?_
  obtain own | relays := ne_or_eq plan.strategy (.relay t)
  · exact own_request own _
  -- The request before a relay is a stair under Bob's own mask, so Lemma 7.2 applies to it.
  have succ : (before t).val + 1 = t := Nat.sub_add_cancel (by omega)
  have previous : y (before t) = stair A (before t) <• g (before t) := by
    have reached : (before t).val ≤ plan.strategy.level k a := by grind [Strategy.level]
    simp only [y, requested, ite_eq_left reached, requestMasks, ite_eq_right (relay_round relays).2]
  have step := moves_under_a_mask A (g (before t)) (t := before t) (by omega)
  -- So the relayed request lies over the next stair if `a = 1`, and over the base code if `a = 0`.
  rw [previous]
  cases a
  · simp [onCodes, y, requested, requestMasks, relays, Strategy.sends, Strategy.level, mul_smul,
      show ¬t.val ≤ t.val - 1 by omega]
  · simp [onCodes, y, requested, requestMasks, relays, Strategy.sends, Strategy.level, mul_smul, step, succ]

/-- Bob's guess in a real run. It is the ideal one unless the base code has a zero column. -/
def realGuess (x : Omega F n k × Choices k) : Bool := x.2.guess (x.2.a || hasZeroColumn (baseCode x.1.1))

/-- **Lemma 8.2, the guess.** At the bottom, Alice's answer to "stay" is a masked copy of `x_L` if `a = 1`, and of the
base code if `a = 0`. -/
theorem guess_of_a_real_run (coins : (Bool × AliceMasks F n k) × BobCoins F n k) :
    ((onCodes F n k).play coins.1 coins.2).bob = realGuess (effective coins) := by
  rw [Conversation.guess_eq _ _ _ (Fin.last k) rfl, transcript_of_a_real_run]
  refine (effective coins).2.guess_congr fun bottom => ?_
  cases (effective coins).2.a <;> simp [bottom, idealView, requested]

end WalkingOut.Security
