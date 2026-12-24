import ConstantNoise.Coins.Steps

/-!
# The sequential search, and a potential function for it

Coins are drawn one after the other, and only a small share of them is good. Each coin starts with some credit, which
stands for the logarithm of the likelihood ratio in Wald's test. Its results add to the credit or take from it, and the
coin is dropped as soon as the credit runs out. Most good coins are dropped too, but there is no shortage of coins.

The paper's search makes an attempt whenever a coin has survived long enough. Ours is simpler: it runs for a fixed
number of steps and returns the coin that it then holds, so that there is only one attempt.
-/

noncomputable section
namespace ConstantNoise
open Real

/-- The credit of a new coin, and what a result adds to it. The bounds let a program keep the credit in 400 bits. -/
structure SearchRule where
  start : ℕ
  gain : Bool → ℤ
  start_le : start ≤ 2 ^ 360
  gain_le : ∀ b, |gain b| ≤ 2 ^ 200

variable {C : Type} (rule : SearchRule)

/-- The credit after a toss. Once it has run out it no longer changes. -/
def SearchRule.next (credit : ℤ) (heads : Bool) : ℤ := if 0 ≤ credit then credit + rule.gain heads else credit

def creditAfter (toss : Law Bool) : (tosses : ℕ) → (credit : ℤ) → Law ℤ
  | 0, credit => .pure credit
  | B + 1, credit => toss.bind fun heads => creditAfter toss B (rule.next credit heads)

variable (draw : Law C) (toss : C → Law Bool) (B : ℕ)

/-- The coin that is held after `N` more steps. A step tosses the current coin `B` times, so that these tosses can share
the work of preparing it. -/
def searchFrom : (N : ℕ) → C → (credit : ℤ) → Law C
  | 0, c, _ => .pure c
  | N + 1, c, credit => (creditAfter rule (toss c) B credit).bind fun credit =>
    if 0 ≤ credit then searchFrom N c credit else draw.bind fun c => searchFrom N c rule.start

def search (N : ℕ) : Law C := draw.bind fun c => searchFrom rule draw toss B N c rule.start

variable {rule draw toss B} {good null : C → Prop} {t ω g A ρ : ℝ}

theorem creditAfter_of_neg {toss : Law Bool} {x : ℤ} (h : ¬0 ≤ x) : creditAfter rule toss B x = .pure x := by
  induction B with
  | zero => rfl
  | succ B ih => simp only [creditAfter, SearchRule.next, ite_eq_right h, ih, Law.bind_const]

/-- A toss shrinks the mean of the potential `Φ` by the factor `ρ`. At the moment when the credit runs out, the potential
is large enough to pay for the rest of the step and still be at least 1. -/
structure Shrinks (rule : SearchRule) (toss : Law Bool) (B : ℕ) (ρ : ℝ) (Φ : ℤ → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ Φ x
  mean : ∀ x, (toss.ex fun heads => Φ (x + rule.gain heads)) ≤ ρ * Φ x
  dropped : ∀ x heads, 0 ≤ x → x + rule.gain heads < 0 → 1 ≤ ρ ^ B * Φ (x + rule.gain heads)

/-- Optional stopping, over one step. -/
theorem Shrinks.step {toss : Law Bool} {Φ : ℤ → ℝ} (h : Shrinks rule toss B ρ Φ) (ρ0 : 0 ≤ ρ) (ρ1 : ρ ≤ 1) {j : ℕ}
    (le : j ≤ B) {x : ℤ} (x0 : 0 ≤ x) : ((creditAfter rule toss j x).ex fun y => if 0 ≤ y then Φ y else 1) ≤ ρ ^ j * Φ x := by
  induction j generalizing x with
  | zero => rw [creditAfter, Law.ex_pure, ite_eq_left x0, pow_zero, one_mul]
  | succ j ih =>
    rw [creditAfter, Law.ex_bind, pow_succ, mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.mean x) (pow_nonneg ρ0 j))
    rw [← Law.ex_const_mul]
    refine Law.ex_mono _ fun heads => ?_
    rw [SearchRule.next, ite_eq_left x0]
    by_cases alive : 0 ≤ x + rule.gain heads
    · exact ih (by omega) alive
    · rw [creditAfter_of_neg alive, Law.ex_pure, ite_eq_right alive]
      exact (h.dropped x heads x0 (not_le.1 alive)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ρ0 ρ1 (by omega)) (h.nonneg _))

/-- The value of a new coin, from the values of good and of null coins. An exceptional coin may be worth nothing. -/
theorem value_of_new_coin {V : C → ℝ} {a : ℝ} (t0 : 0 ≤ t) (ω0 : 0 ≤ ω) (g0 : 0 ≤ g) (g1 : g ≤ 1) (hA : A * (g + ω) = g)
    (a0 : 0 ≤ a) (aA : a ≤ A) (A1 : A ≤ 1) (often : t ≤ draw.pr good)
    (seldom : (draw.pr fun c => ¬good c ∧ ¬null c) ≤ ω * t) (nonneg : ∀ c, 0 ≤ V c)
    (ofGood : ∀ c, good c → 1 - (1 - A + a) * (1 - g) ≤ V c) (ofNull : ∀ c, null c → A - a * exp (t * (g + ω)) ≤ V c) :
    A - a ≤ draw.ex V := by
  classical
  have y0 : 0 ≤ t * (g + ω) := by positivity
  have E1 := one_le_exp y0
  have Ey : exp (t * (g + ω)) * (1 - t * (g + ω)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (one_sub_le_exp_neg (t * (g + ω))) (exp_nonneg (t * (g + ω)))
    rwa [← exp_add, add_neg_cancel, exp_zero] at this
  generalize exp (t * (g + ω)) = E at *
  -- A good coin is worth at least G, and a null coin at least Z.
  obtain ⟨G, hG⟩ : ∃ G, G = 1 - (1 - A + a) * (1 - g) := ⟨_, rfl⟩
  obtain ⟨Z, Z0, Zlo, Zhi, ofNull⟩ : ∃ Z, 0 ≤ Z ∧ A - a * E ≤ Z ∧ Z ≤ A - a ∧ ∀ c, null c → Z ≤ V c :=
    ⟨max 0 (A - a * E), le_max_left _ _, le_max_right _ _,
      max_le (by linarith) (by linarith [mul_le_mul_of_nonneg_left E1 a0]), fun c h => max_le (nonneg c) (ofNull c h)⟩
  have ZG : Z ≤ G := by linarith [mul_nonneg g0 (show 0 ≤ 1 - A + a by linarith)]
  have each (c) : Z + (if good c then G - Z else 0) - (if ¬good c ∧ ¬null c then Z else 0) ≤ V c := by
    by_cases h : good c
    · rw [ite_eq_left h, ite_eq_right fun e => e.1 h]; linarith [ofGood c h]
    by_cases h' : null c
    · rw [ite_eq_right h, ite_eq_right fun e => e.2 h']; linarith [ofNull c h']
    · rw [ite_eq_right h, ite_eq_left ⟨h, h'⟩]; linarith [nonneg c]
  have mean := draw.ex_mono each
  rw [Law.ex_sub, Law.ex_add, Law.ex_const, Law.ex_ite, Law.ex_ite] at mean
  have loss : (A - a - Z) * (1 - t - ω * t) ≤ a * (t * (g + ω)) := by
    rcases le_total (1 - t - ω * t) 0 with h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) h).trans (mul_nonneg a0 y0)
    · calc _ ≤ a * (E - 1) * (1 - t * (g + ω)) :=
            mul_le_mul (by linarith) (by linarith [mul_le_mul_of_nonneg_left g1 t0]) h (mul_nonneg a0 (by linarith))
        _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left Ey a0]
  have balance : t * (A * (g + ω)) = t * g := by rw [hA]
  have tG : t * G = t * (1 - (1 - A + a) * (1 - g)) := by rw [hG]
  linarith [mul_le_mul_of_nonneg_right often (sub_nonneg.2 ZG), mul_le_mul_of_nonneg_right seldom Z0]

/-- Suppose that the potential `Φ` shrinks for good coins, and `Ψ` for null coins. In the application they are about 1 / Z
and Z^ν, for the likelihood ratio Z. Then the chance of holding a good coin approaches `A` at the same rate. Here `g` is
a lower bound on the chance that a good coin is never dropped. -/
theorem search_converges {Φ Ψ : ℤ → ℝ} (t0 : 0 ≤ t) (ω0 : 0 ≤ ω) (g0 : 0 ≤ g) (g1 : g ≤ 1) (A0 : 0 ≤ A) (A1 : A ≤ 1)
    (hA : A * (g + ω) = g) (ρ0 : 0 ≤ ρ) (ρ1 : ρ ≤ 1) (often : t ≤ draw.pr good)
    (seldom : (draw.pr fun c => ¬good c ∧ ¬null c) ≤ ω * t) (survives : Φ rule.start ≤ 1 - g)
    (brief : Ψ rule.start ≤ exp (t * (g + ω))) (alive : ∀ x, 0 ≤ x → 1 ≤ Ψ x)
    (ofGood : ∀ c, good c → Shrinks rule (toss c) B ρ Φ)
    (ofNull : ∀ c, null c → Shrinks rule (toss c) B ρ Ψ) (N : ℕ) :
    A - A * (ρ ^ B) ^ N ≤ (search rule draw toss B N).pr good := by
  -- With N steps to go, these are lower bounds on the value of holding a coin.
  let V (N c x) := (searchFrom rule draw toss B N c x).pr good
  let Bounds (N : ℕ) := ∀ c, ∀ x : ℤ, 0 ≤ x → (good c → 1 - (1 - A + A * (ρ ^ B) ^ N) * Φ x ≤ V N c x) ∧
    (null c → A - A * (ρ ^ B) ^ N * Ψ x ≤ V N c x)
  have a0 (N : ℕ) : 0 ≤ A * (ρ ^ B) ^ N := by positivity
  have K0 (N : ℕ) : 0 ≤ 1 - A + A * (ρ ^ B) ^ N := by linarith [a0 N]
  have fresh (N) (h : Bounds N) : A - A * (ρ ^ B) ^ N ≤ (search rule draw toss B N).pr good := by
    have start (c) := h c rule.start (Int.natCast_nonneg _)
    refine value_of_new_coin (V := fun c => V N c rule.start) t0 ω0 g0 g1 hA (a0 N)
      (mul_le_of_le_one_right A0 (pow_le_one₀ (by positivity) (pow_le_one₀ ρ0 ρ1))) A1 often seldom
      (fun c => Law.pr_nonneg _ _) (fun c hc => le_trans ?_ ((start c).1 hc)) fun c hc => le_trans ?_ ((start c).2 hc)
    · linarith [mul_le_mul_of_nonneg_left survives (K0 N)]
    · linarith [mul_le_mul_of_nonneg_left brief (a0 N)]
  refine fresh N ?_
  induction N with
  | zero =>
    refine fun c x x0 => ⟨fun hc => ?_, fun _ => le_trans ?_ (Law.pr_nonneg _ _)⟩
    · classical
      rw [show V 0 c x = 1 from (Law.pr_pure c good).trans (ite_eq_left hc)]
      linarith [mul_nonneg (K0 0) ((ofGood c hc).nonneg x)]
    · linarith [mul_le_mul_of_nonneg_left (alive x x0) A0]
  | succ N ih =>
    intro c x x0
    have step {Θ : ℤ → ℝ} (h : Shrinks rule (toss c) B ρ Θ) {top K : ℝ} (K0 : 0 ≤ K)
        (kept : ∀ y, 0 ≤ y → top - K * Θ y ≤ V N c y) (new : top - K = A - A * (ρ ^ B) ^ N) :
        top - K * (ρ ^ B * Θ x) ≤ V (N + 1) c x := by
      refine le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left (h.step ρ0 ρ1 le_rfl x0) K0) _) ?_
      rw [← Law.ex_const_mul, ← (creditAfter rule (toss c) B x).ex_const top, ← Law.ex_sub]
      simp only [V, searchFrom, Law.pr_bind]
      refine Law.ex_mono _ fun y => ?_
      split_ifs with y0
      · exact kept y y0
      · rw [mul_one, new]; exact fresh N ih
    refine ⟨fun hc => le_trans ?_ (step (ofGood c hc) (K0 N) (fun y y0 => (ih c y y0).1 hc) (by ring)),
      fun hc => le_trans (le_of_eq (by ring)) (step (ofNull c hc) (a0 N) (fun y y0 => (ih c y y0).2 hc) rfl)⟩
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_left (pow_le_one₀ (n := B) ρ0 ρ1) (mul_nonneg (sub_nonneg.2 A1) ((ofGood c hc).nonneg x))]

end ConstantNoise
