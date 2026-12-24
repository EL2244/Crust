import SignatureFloors.PolynomialCostStatements
import SignatureFloors.HonestLengthStatement
import RedrawFloors.RedrawBasics
import Mathlib.Analysis.Complex.ExponentialBounds
open Real
open scoped Classical
noncomputable section
namespace PlainSigFloors
section
variable {X Y M R0 R SK PK S : Type}

def Late.forger : Late X Y M S → Forger X Y M S
  | .giveup => .giveup
  | .out m s => .out m s
  | .query x k => .query x fun y => (k y).forger
  | .sample _ _ => .giveup
  | @Late.coin _ _ _ _ Ω _ L k => .coin Ω L fun ω => (k ω).forger
def Early.forger : Early X Y M S → Forger X Y M S
  | .late a => a.forger
  | .query x k => .query x fun y => (k y).forger
  | .sign m k => .sign m fun s => (k s).forger
  | @Early.coin _ _ _ _ Ω _ L k => .coin Ω L fun ω => (k ω).forger
def Forger.early : Forger X Y M S → Early X Y M S
  | .giveup => .late .giveup
  | .out m s => .late (.out m s)
  | .query x k => .query x fun y => (k y).early
  | .sign m k => .sign m fun s => (k s).early
  | @Forger.coin _ _ _ _ Ω _ L k => .coin Ω L fun ω => (k ω).early

lemma Late.forger_cost : ∀ (a : Late X Y M S) N T U, a.Calls T → T ≤ U → a.forger.Cost N U
  | .giveup, _, _, _, _, _ => trivial
  | .out _ _, _, _, _, _, _ => trivial
  | .query _ k, _, _, _, h, e => ⟨h.1.trans e, fun y => (k y).forger_cost _ _ _ (h.2 y) (by omega)⟩
  | .sample _ _, _, _, _, _, _ => trivial
  | @Late.coin _ _ _ _ _ _ _ k, _, _, _, h, e => fun ω => (k ω).forger_cost _ _ _ (h ω) e
lemma Early.forger_cost : ∀ (a : Early X Y M S) N T N' U, a.Calls N T → N ≤ N' → N + T ≤ U →
    a.forger.Cost N' U
  | .late a, _, _, _, _, h, _, e => a.forger_cost _ _ _ h (by omega)
  | .query _ k, _, _, _, _, h, n, e => ⟨by have := h.1; omega,
      fun y => (k y).forger_cost _ _ _ _ (h.2 y) n (by have := h.1; omega)⟩
  | .sign _ k, _, _, _, _, h, n, e => ⟨h.1.trans n, by have := h.1; omega,
      fun s => (k s).forger_cost _ _ _ _ (h.2 s) (by omega) (by have := h.1; omega)⟩
  | @Early.coin _ _ _ _ _ _ _ k, _, _, _, _, h, n, e => fun ω => (k ω).forger_cost _ _ _ _ (h ω) n e
lemma Forger.early_ok : ∀ (b : Forger X Y M S) N T U, b.Cost N T → T ≤ U →
    b.early.Plain ∧ b.early.Calls N U
  | .giveup, _, _, _, _, _ => ⟨trivial, trivial⟩
  | .out _ _, _, _, _, _, _ => ⟨trivial, trivial⟩
  | .query _ k, _, _, _, h, e => ⟨fun y => ((k y).early_ok _ _ _ (h.2 y) le_rfl).1, h.1.trans e,
      fun y => ((k y).early_ok _ _ _ (h.2 y) (by omega)).2⟩
  | .sign _ k, _, _, _, h, e => ⟨fun s => ((k s).early_ok _ _ _ (h.2.2 s) le_rfl).1, h.1,
      fun s => ((k s).early_ok _ _ _ (h.2.2 s) (by omega)).2⟩
  | @Forger.coin _ _ _ _ _ _ _ k, _, _, _, h, e => ⟨fun ω => ((k ω).early_ok _ _ _ (h ω) e).1,
      fun ω => ((k ω).early_ok _ _ _ (h ω) e).2⟩

variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
variable (sc : Scheme X Y M R0 R SK PK S) (sk : SK) (pk : PK) (f : X → Y)

lemma Scheme.forges_late : ∀ (a : Late X Y M S) ms, a.Plain →
    sc.forges sk pk f a.forger ms = sc.winLate pk ms a f
  | .giveup, _, _ => rfl
  | .out _ _, _, _ => rfl
  | .query x k, ms, h => Scheme.forges_late (k (f x)) ms (h _)
  | .sample _ _, _, h => h.elim
  | @Late.coin _ _ _ _ _ _ L k, ms, h => congrArg L.E (funext fun ω => Scheme.forges_late (k ω) ms (h ω))
lemma Scheme.forges_early : ∀ (a : Early X Y M S) ms, a.Plain →
    sc.forges sk pk f a.forger ms = sc.winEarly sk pk f a ms
  | .late a, ms, h => sc.forges_late sk pk f a ms h
  | .query x k, ms, h => Scheme.forges_early (k (f x)) ms (h _)
  | .sign _ k, _, h => congrArg sc.coin.E (funext fun _ => Scheme.forges_early (k _) _ (h _))
  | @Early.coin _ _ _ _ _ _ L k, ms, h => congrArg L.E (funext fun ω => Scheme.forges_early (k ω) ms (h ω))
lemma Scheme.winEarly_early : ∀ (b : Forger X Y M S) ms,
    sc.winEarly sk pk f b.early ms = sc.forges sk pk f b ms
  | .giveup, _ => rfl
  | .out _ _, _ => rfl
  | .query x k, ms => Scheme.winEarly_early (k (f x)) ms
  | .sign _ k, _ => congrArg sc.coin.E (funext fun _ => Scheme.winEarly_early (k _) _)
  | @Forger.coin _ _ _ _ _ _ L k, ms => congrArg L.E (funext fun ω => Scheme.winEarly_early (k ω) ms)

lemma Scheme.euf_forger {A : PK → Early X Y M S} (h : ∀ k, (A k).Plain) :
    (sc.euf fun k => (A k).forger) = sc.adv A := by
  simp only [Scheme.euf, Scheme.adv, sc.forges_early _ _ _ _ _ (h _)]
lemma Scheme.adv_early (B : PK → Forger X Y M S) : (sc.adv fun k => (B k).early) = sc.euf B := by
  simp only [Scheme.euf, Scheme.adv, sc.winEarly_early]

/-- The level gives the hypothesis of the main theorems. -/
lemma HasLevel.plain {win : (PK → Forger X Y M S) → ℝ} {lam : ℝ} {qs N T : ℕ} (h : HasLevel win lam qs)
    {A : PK → Early X Y M S} (hN : N ≤ qs) (hT : 1 ≤ T) (hA : ∀ k, (A k).Calls N T) :
    (win fun k => (A k).forger) ≤ (N + T) / 2 ^ lam := by
  exact_mod_cast h _ (N + T) (by omega) fun k => (A k).forger_cost _ _ _ _ (hA k) hN le_rfl

lemma Scheme.Joint.mono {Q0 q v q' v' : ℕ} (h : sc.Joint Q0 q v) (hq : q ≤ q') (hv : min v q ≤ v') :
    sc.Joint Q0 q' v' :=
  ⟨h.gen, fun r f ρ => (h.run r f ρ).trans hq, fun r f ρ => (le_min (h.ver r f ρ)
    ((Finset.card_le_card Finset.subset_union_right).trans (h.run r f ρ))).trans hv⟩
end

lemma Scheme.Bounds.joint {X Y M R0 R SK PK S : Type} [Fintype X] [Fintype Y] [Fintype M] [Nonempty M]
    [Fintype R0] [Fintype R] {sc : Scheme X Y M R0 R SK PK S} {Q0 qS v Q q v' : ℕ}
    (h : sc.Bounds Q0 qS v) (h0 : Q0 ≤ Q) (hq : qS + v ≤ q) (hv : v ≤ v') : sc.Joint Q q v' := by
  have a : ∀ r f ρ, (sc.V r f ρ f).card ≤ v := fun r f ρ =>
    (List.toFinset_card_le _).trans ((h.ver _ _ _).len f)
  refine ⟨fun r f => ((List.toFinset_card_le _).trans ((h.gen r).len f)).trans h0, fun r f ρ => ?_,
    fun r f ρ => (a r f ρ).trans hv⟩
  exact ((Finset.card_union_le _ _).trans (add_le_add
    ((List.toFinset_card_le _).trans ((h.sign _ _ _).len f)) (a r f ρ))).trans hq

theorem plainGame : PlainGame := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
  ⟨fun A h => ⟨fun k => (A k).forger, fun k => (A k).forger_cost _ _ _ _ (h k).2 le_rfl le_rfl,
      fun sc => sc.euf_forger fun k => (h k).1⟩,
    fun B h => ⟨fun k => (B k).early, fun k => (B k).early_ok _ _ _ (h k) le_rfl, fun sc => sc.adv_early B⟩⟩

/-- The parameters at which the main theorems are used: q' = ⌈lam^(d+1)⌉. -/
lemma poly_par (c d : ℕ) {ε : ℝ} (e0 : 0 < ε) (a : ℝ) : ∃ lam0 : ℝ, ∀ lam ≥ lam0, ∀ (Q0 q : ℕ) (G : ℝ),
    Q0 ≤ lam ^ d → q ≤ lam ^ d → 2 ^ (ε * lam) ≤ G →
    1 ≤ lam ∧ a ≤ lam ^ 2 / logb 2 lam ^ 2 ∧ ∃ q' : ℕ, q ≤ q' ∧ 2 ≤ q' ∧ lam ≤ q' ∧ c * logb 2 q' ≤ lam ∧
      ε / (2 * (d + 2) ^ 2) * lam / logb 2 lam ^ 2
        ≤ logb 2 (G / ((1 + Q0) * (q' : ℝ) ^ c)) / logb 2 q' ^ 2 ∧ logb 2 q' ≤ (d + 2) * logb 2 lam := by
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = (d + 2) * (c + 1) := ⟨_, rfl⟩
  have D0 : (0 : ℝ) ≤ D := by positivity
  refine ⟨(3 * D * (1 + 2 / ε)) ^ 2 + 2 + 9 * |a|, fun lam hl Q0 q G h0 hq hG => ?_⟩
  have s0 := sq_nonneg (3 * D * (1 + 2 / ε))
  have a0 := abs_nonneg a
  have l2 : 2 ≤ lam := by linarith
  have l1 : 1 ≤ lam := by linarith
  have L1 : 1 ≤ logb 2 lam := by
    rw [le_logb_iff_rpow_le (by norm_num) (by linarith)]; simpa using l2
  have r0 := sqrt_nonneg lam
  have rr := mul_self_sqrt (show 0 ≤ lam by linarith)
  have r1 : 3 * D * (1 + 2 / ε) ≤ √lam := le_sqrt_of_sq_le (by linarith)
  have r2 : logb 2 lam ≤ 3 * √lam := by
    have := log_le_sub_one_of_pos (sqrt_pos.2 (show 0 < lam by linarith))
    rw [log_sqrt (by linarith)] at this
    rw [logb, div_le_iff₀ (log_pos (by norm_num))]
    nlinarith [log_two_gt_d9]
  have r3 : D * (1 + 2 / ε) * logb 2 lam ≤ lam := by
    calc _ ≤ D * (1 + 2 / ε) * (3 * √lam) := by gcongr
      _ = 3 * D * (1 + 2 / ε) * √lam := by ring
      _ ≤ √lam * √lam := by gcongr
      _ = _ := rr
  have DL : 0 ≤ D * logb 2 lam := by positivity
  have r4 : D * logb 2 lam ≤ lam := by
    have : 0 ≤ D * logb 2 lam * (2 / ε) := by positivity
    linarith
  have r5 : D * logb 2 lam ≤ ε * lam / 2 := by
    have : D * logb 2 lam * (2 / ε) ≤ lam := by linarith
    rw [← mul_div_assoc, div_le_iff₀ e0] at this; linarith
  have p1 : lam ^ d ≤ lam ^ (d + 1) := pow_le_pow_right₀ l1 (by omega)
  have p2 : lam ≤ lam ^ (d + 1) := le_self_pow₀ l1 (by omega)
  have p3 : lam ^ (d + 1) + 1 ≤ lam ^ (d + 2) := by rw [pow_succ lam (d + 1)]; nlinarith
  have c1 := Nat.le_ceil (lam ^ (d + 1))
  have c2 := (Nat.ceil_lt_add_one (show 0 ≤ lam ^ (d + 1) by positivity)).le.trans p3
  refine ⟨l1, ?_, ⌈lam ^ (d + 1)⌉₊, ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    have : logb 2 lam ^ 2 ≤ 9 * lam := by nlinarith
    calc _ ≤ |a| * (9 * lam) := mul_le_mul (le_abs_self a) this (by positivity) a0
      _ ≤ _ := by nlinarith
  generalize ⌈lam ^ (d + 1)⌉₊ = q' at *
  have q2 : (2 : ℝ) ≤ q' := by linarith
  have m1 : 1 ≤ logb 2 q' := by
    rw [le_logb_iff_rpow_le (by norm_num) (by linarith)]; simpa using q2
  have m2 : logb 2 q' ≤ (d + 2) * logb 2 lam := by
    have := logb_le_logb_of_le (b := 2) (by norm_num) (by linarith) c2
    rwa [logb_pow, Nat.cast_add, Nat.cast_ofNat] at this
  have eD : (D : ℝ) = (d + 2) * (c + 1) := by rw [hD]; push_cast; ring
  have m3 : ε * lam / 2 ≤ logb 2 (G / ((1 + Q0) * (q' : ℝ) ^ c)) := by
    have b : (1 + Q0) * (q' : ℝ) ^ c ≤ lam ^ D := by
      rw [hD, pow_mul, pow_succ' _ c]; gcongr; linarith
    have g0 : (0 : ℝ) < 2 ^ (ε * lam) := by positivity
    have := logb_le_logb_of_le (b := 2) (by norm_num) (by positivity)
      (div_le_div₀ (g0.le.trans hG) hG (by positivity) b)
    rw [logb_div g0.ne' (by positivity), logb_rpow (by norm_num) (by norm_num), logb_pow] at this
    linarith
  refine ⟨by exact_mod_cast hq.trans (p1.trans c1), by exact_mod_cast q2, by linarith, ?_, ?_, m2⟩
  · have := mul_le_mul_of_nonneg_left m2 (show (0 : ℝ) ≤ c by positivity)
    have : (0 : ℝ) ≤ (d + 2) * logb 2 lam := by positivity
    rw [eD] at r4; linarith
  · calc _ = ε * lam / 2 / ((d + 2) * logb 2 lam) ^ 2 := by field_simp
      _ ≤ _ := div_le_div₀ (le_trans (by positivity) m3) m3 (by positivity) (by gcongr)

lemma min_ge {ε lam r : ℝ} {qs : ℕ} (l1 : 1 ≤ lam) (r0 : 0 < r) (r8 : r ≤ 8) (h : (2 : ℝ) ^ (ε * lam) ≤ qs) :
    (2 : ℝ) ^ (min ε (1 / 8) * lam) ≤ min (qs : ℝ) (2 ^ (lam / r)) := by
  refine le_min (le_trans ?_ h) ?_ <;> refine rpow_le_rpow_of_exponent_le (by norm_num) ?_
  · gcongr; exact min_le_left ..
  · calc _ ≤ 1 / 8 * lam := by gcongr; exact min_le_right ..
      _ = lam / 8 := by ring
      _ ≤ _ := by gcongr

theorem polyQueries_of (H : ForgerCostLevelCalls) : PolyQueries := by
  obtain ⟨c, c0, H⟩ := H
  intro d ε e0
  have e1 : 0 < min ε (1 / 8) := lt_min e0 (by norm_num)
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = min ε (1 / 8) / (2 * (d + 2) ^ 2) := ⟨_, rfl⟩
  have κ0 : 0 < κ := by rw [hκ]; positivity
  have C : (0 : ℝ) < c := by exact_mod_cast c0
  obtain ⟨lam0, P⟩ := poly_par c d e1 (2 * c / κ)
  refine ⟨κ / c, max lam0 1, by positivity, ?_⟩
  intro X Y M R0 R C SK PK S _ _ _ _ _ _ _ sc Q0 q v qs lam hl ⟨h0, hq, hs, hM⟩ hb hα hL
  have l1 := (le_max_right _ _).trans hl
  obtain ⟨-, a, q', b1, b2, b3, b4, b5, -⟩ := P lam ((le_max_left _ _).trans hl) Q0 q _ h0 hq
    (min_ge l1 two_pos (by norm_num) hs)
  have key := H X Y M R0 R C SK PK S sc Q0 (max 1 (min v q)) q' qs lam
    (fun c => (hb c).mono _ b1 (le_max_right _ _)) (le_max_left _ _) (by omega) b2
    (by exact_mod_cast (one_le_rpow one_le_two (by positivity)).trans hs) hα b3 b4 hM
    fun A N T hN hT hA => by
      have := hL.plain hN hT fun k => (hA k).2
      simp only [CScheme.euf, Scheme.euf_forger _ fun k => (hA k).1] at this
      exact this
  rw [← hκ] at b5
  have z : κ / c * lam ^ 2 / logb 2 lam ^ 2 ≤ (max 1 (min v q) : ℕ) := by
    refine le_trans ?_ key
    rw [mul_div_assoc (1 / c * lam)]
    calc _ = 1 / c * lam * (κ * lam / logb 2 lam ^ 2) := by ring
      _ ≤ _ := by gcongr
  have w : 2 ≤ κ / c * lam ^ 2 / logb 2 lam ^ 2 := by
    calc (2 : ℝ) = κ / c * (2 * c / κ) := by field_simp
      _ ≤ κ / c * (lam ^ 2 / logb 2 lam ^ 2) := by gcongr
      _ = _ := by ring
  have : 2 ≤ max 1 (min v q) := by exact_mod_cast w.trans z
  exact z.trans (by exact_mod_cast (by omega : max 1 (min v q) ≤ v))

theorem polyLength_of (H : HonestLengthFloor) : PolyLength := by
  obtain ⟨c, c0, H⟩ := H
  intro d ε e0
  have e1 : 0 < min ε (1 / 8) := lt_min e0 (by norm_num)
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = min ε (1 / 8) / (2 * (d + 2) ^ 2) := ⟨_, rfl⟩
  have κ0 : 0 < κ := by rw [hκ]; positivity
  have C : (0 : ℝ) < c := by exact_mod_cast c0
  obtain ⟨lam0, P⟩ := poly_par c d e1 (2 * c ^ 2 / κ)
  refine ⟨κ / (2 * c), max lam0 1, by positivity, ?_⟩
  intro X Y M R0 R SK PK S _ _ _ _ _ _ sc S0 Q0 q qs l lam hl ⟨h0, hq, hs, hM⟩ hb hα hL hd h1 h2
  have l1 := (le_max_right _ _).trans hl
  obtain ⟨-, a, q', b1, b2, b3, b4, b5, -⟩ := P lam ((le_max_left _ _).trans hl) Q0 q _ h0 hq
    (min_ge l1 (show (0 : ℝ) < 8 by norm_num) le_rfl hs)
  have key := H X Y M R0 R SK PK S sc S0 Q0 q' qs l lam (hb.mono _ b1 (by omega)) hd h1 h2 b2
    (by exact_mod_cast (one_le_rpow one_le_two (by positivity)).trans hs) hα b3 b4 hM
    fun A N T hN hT hA => sc.euf_forger (fun k => (hA k).1) ▸ hL.plain hN hT fun k => (hA k).2
  rw [← hκ] at b5
  have z : 1 / c * lam ^ 2 * (κ * lam / logb 2 lam ^ 2) - c ≤ l := by
    refine le_trans ?_ key
    rw [mul_div_assoc (1 / c * lam ^ 2)]
    gcongr
  have w : c ≤ κ / (2 * c) * lam ^ 3 / logb 2 lam ^ 2 := by
    calc (c : ℝ) = κ / (2 * c) * 1 * (2 * c ^ 2 / κ) := by field_simp
      _ ≤ κ / (2 * c) * lam * (lam ^ 2 / logb 2 lam ^ 2) := by gcongr
      _ = _ := by ring
  have e : 1 / c * lam ^ 2 * (κ * lam / logb 2 lam ^ 2) = 2 * (κ / (2 * c) * lam ^ 3 / logb 2 lam ^ 2) := by
    field_simp
  linarith
end PlainSigFloors
#print axioms PlainSigFloors.plainGame
