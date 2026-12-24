import SatTimeSpace.Loop
import SatTimeSpace.Optimality.Nonexistence
/-!
# The reduced rules of Buss and Williams (Section 11.4)

A speedup, together with the slowdown that later removes its quantifier, is Subdivision followed by
Slowdown. So the reduced rules can do no more than the system without hiding. They can run the loop
with segments verified step by step, so they also do no less.
-/
namespace SatTimeSpace.AlternationTrading
open RuleSystem Relation

variable {c a₀ b a a₁ x τ₁ τ : ℝ}

/-! ## No refutation for c ≥ 2 cos(π/7) -/

/-- An invariant of the lines derived from DTS(n^a₀). A line without quantifiers has a ≥ a₀.
Otherwise, take any τ that the system without hiding derives for the last stage and that is at
least the exponent before the last quantifier, and remove the last quantifier by a slowdown to c τ.
The result has the invariant again. -/
def NoGain (c a₀ : ℝ) : List ℝ → ℝ → Prop
  | [], a => a₀ ≤ a
  | b :: l, a => ∀ τ, Derivable .withoutHiding c ⟨0, 0, b, a, if b = 0 then a else 0⟩ τ →
      l.headD 0 ≤ τ → NoGain c a₀ l (c * τ)

theorem Rule.noGain {line next : Line} (rule : Rule c line next) (above : c₀ ≤ c) (start : 0 ≤ a₀)
    (h : NoGain c a₀ line.exponents line.time) : NoGain c a₀ next.exponents next.time := by
  cases rule with
  | initialization a =>
    -- The system derives no fast speedup.
    have h : a₀ ≤ a := h
    intro τ derivation _
    rw [ite_eq_left rfl] at derivation
    exact h.trans (critical_withoutHiding.no_fast_speedup above (start.trans h) derivation)
  | speedup b l a x x_nonneg x_le =>
    -- Subdivision, followed by Slowdown.
    refine fun τ₁ first long τ second => h τ (.subdivision x x_nonneg x_le ?_)
    rw [show min (if b = 0 then a else 0) (a - x) = if b = 0 then a - x else 0 by
      split_ifs; exacts [min_eq_right (by linarith), min_eq_left (by linarith)]]
    exact .slowdown 0 (max x b) τ₁ le_rfl (le_max_right _ _) long (by rw [zero_add x, max_comm])
      first second
  | slowdown b l a =>
    -- Execution.
    exact h _ (.execution (by simp)) (le_max_left _ _)

/-- **Corollary 11.4.** -/
theorem no_refutation (above : c₀ ≤ c) : ¬ HasRefutation c := by
  rintro ⟨a, a', nonneg, gain, derivation⟩
  suffices ∀ line, ReflTransGen (Rule c) ⟨[], a⟩ line → NoGain c a line.exponents line.time from
    not_le.2 gain (this _ derivation)
  intro line derivation
  induction derivation with
  | refl => exact le_refl a
  | tail _ rule ih => exact rule.noGain above (by linarith) ih

/-! ## A refutation for c < 2 cos(π/7) -/

/-- A line that ends with Q^b DTS(n^a), or with smaller exponents, can be rewritten without removing
that quantifier until both exponents are at most τ. -/
def Reduces (c b a τ : ℝ) : Prop :=
  ∀ l b' a', b' ≤ b → 0 ≤ a' → a' ≤ a →
    ∃ b'' ≤ τ, ∃ a'' ≤ τ, ReflTransGen (Rule c) ⟨b' :: l, a'⟩ ⟨b'' :: l, a''⟩

theorem Reduces.stop (hb : b ≤ τ) (ha : a ≤ τ) : Reduces c b a τ :=
  fun _ b' a' hb' _ ha' => ⟨b', hb'.trans hb, a', ha'.trans ha, .refl⟩

/-- Guess n^x checkpoints, reduce an interval, remove the new quantifier, and reduce the result. -/
theorem Reduces.checkpoints (hc : 0 ≤ c) (hx : 0 ≤ x) (hb : b ≤ x) (long : x ≤ τ₁) (ha₁ : 0 ≤ a₁)
    (covers : a ≤ x + a₁) (interval : Reduces c b a₁ τ₁) (rest : Reduces c x (c * τ₁) τ) :
    Reduces c b a τ := by
  intro l b' a' hb' nonneg ha'
  have x_nonneg : 0 ≤ min x a' := le_min hx nonneg
  have guessed : max (min x a') b' ≤ x := max_le (min_le_left _ _) (hb'.trans hb)
  obtain ⟨b₁, hb₁, t₁, ht₁, inner⟩ := interval (max (min x a') b' :: l) b' (a' - min x a') hb'
    (sub_nonneg.2 (min_le_right _ _)) (sub_le_comm.1 (le_min (by linarith) (by linarith)))
  obtain ⟨b₂, hb₂, t₂, ht₂, outer⟩ := rest l _ (c * max (max (min x a') b') (max b₁ t₁)) guessed
    (mul_nonneg hc (le_max_of_le_left (le_max_of_le_left x_nonneg)))
    (mul_le_mul_of_nonneg_left (max_le (guessed.trans long) (max_le hb₁ ht₁)) hc)
  exact ⟨b₂, hb₂, t₂, ht₂,
    ((inner.head (Rule.speedup b' l a' _ x_nonneg (min_le_right _ _))).tail
      (Rule.slowdown ..)).trans outer⟩

/-- The reduced rules can take both steps of the loop (Section 2.2). -/
theorem loop_steps (hc : 1 ≤ c) : Loop.Steps c (fun _ _ => 1) {ν | ∀ a, 0 ≤ a → Reduces c 0 a (ν * a)}
    {γ | ∀ x, 0 ≤ x → Reduces c x (c * (γ * x)) (c * x)} where
  speedup_one _ ha := .stop (by linarith) (by linarith)
  complementation_one _ hx := .stop (le_mul_of_one_le_left hx hc) (by linarith)
  lower ν speedup γ complement hν hγ a ha := by
    have sum_pos : 0 < ν + γ := by linarith
    obtain ⟨t, ht, rfl⟩ : ∃ t, 0 ≤ t ∧ (ν + γ) * t = a :=
      ⟨_, div_nonneg ha sum_pos.le, mul_div_cancel₀ _ sum_pos.ne'⟩
    have many : 0 ≤ ν * t := mul_nonneg hν.le ht
    have apart : 0 ≤ γ * t := mul_nonneg (by linarith) ht
    rw [show c * ν / (ν + γ) * ((ν + γ) * t) = c * (ν * t) by field_simp]
    exact .checkpoints (by linarith) many many (le_mul_of_one_le_left many hγ) apart (by linarith)
      (mul_left_comm ν γ t ▸ speedup _ apart) (complement _ many)
  raise _ _ γ complement _ _ hγ η _ _ fast x hx :=
    have long : x ≤ γ * x := le_mul_of_one_le_left hx hγ
    .checkpoints (by linarith) hx le_rfl long (hx.trans long)
      (by linarith [mul_le_mul_of_nonneg_right fast hx]) (.stop long le_rfl) (complement x hx)

/-- **The bound of Williams.** -/
theorem refutation (hc : 1 < c) (below : c < c₀) : HasRefutation c := by
  have c_pos : 0 < c := by linarith
  obtain ⟨ν, speedup, ν_pos, fast⟩ :=
    (loop_steps hc.le).reach_goal hc Loop.regular_step_by_step ((Loop.progress_step_by_step hc).2 below)
  obtain ⟨b, hb, a, ha, derivation⟩ := speedup 1 zero_le_one [] 0 1 le_rfl zero_le_one le_rfl
  rw [mul_one] at hb ha
  exact ⟨1, c * max 0 (max b a), mul_nonneg c_pos.le (le_max_left _ _),
    (lt_div_iff₀' c_pos).1 ((max_le ν_pos.le (max_le hb ha)).trans_lt fast),
    (derivation.head (Rule.initialization 1)).tail (Rule.slowdown b [] a)⟩

end SatTimeSpace.AlternationTrading
