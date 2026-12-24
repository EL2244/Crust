import SemiHonest.Deterministic.Rehearsal.Priced

/-!
# A stable choice of tests

This is Lemma 8.9, the centre of the proof. A party wants a test that accepts the runs that are much less likely under `ν` than
under `μ`. It takes an algorithm that nearly maximizes

    μ[h - h² / 2 - price · (number of queries)] - ν[h] / τ.

The price makes the choice *local*: the best algorithm is nearly the best within every cheap event. The square makes it
*stable*: two algorithms that are both nearly the best there must nearly agree there, or a coin toss between them would be
better than the best.
-/

noncomputable section
namespace SemiHonest.Deterministic

variable {Z V M : Type}

/-- The parameters of a choice. The test reads `t` messages and asks `S` queries, and an event is cheap if `B` queries decide
it. -/
structure Choice where
  t : ℕ
  B : ℕ
  S : ℕ
  τ : ℝ
  ζ : ℝ
  ζ_pos : 0 < ζ
  ζ_le : ζ ≤ τ
  τ_le : τ ≤ 1
  S_pos : 0 < S
  S_large : 4 * B ≤ S * ζ ^ 4

namespace Choice
variable (p : Choice)

theorem τ_pos : 0 < p.τ := p.ζ_pos.trans_le p.ζ_le

positivity_lemma ζ_pos τ_pos S_pos

/-- The price of one query. -/
def price : ℝ := 1 / (p.S * p.ζ ^ 2)

theorem price_pos : 0 < p.price := by unfold price; positivity

theorem div_S (x : ℝ) : x / p.S = p.ζ ^ 2 * (p.price * x) := by unfold price; field_simp

/-- The objective within the event `F`, for an algorithm with acceptance probability `h` and `c` queries. -/
def value (μ ν : Law (Run Z V M)) (F h c : Run Z V M → ℝ) : ℝ :=
  (μ.ex fun ω => F ω * (h ω - h ω ^ 2 / 2 - p.price * c ω)) - (ν.ex fun ω => F ω * h ω) / p.τ

/-- The test `G`, which asks `c` queries on average, is within `ζ²` of the best on every cheap event (equation 8.2). -/
structure NearlyBest (μ ν : Law (Run Z V M)) (G c : Run Z V M → ℝ) : Prop where
  priced : Priced p.t G c
  test : Test p.t p.S G
  test_cost : Test p.t p.S fun ω => c ω / p.S
  rare : ν.ex G ≤ p.τ
  best : ∀ {F h d}, Test p.t p.B F → Priced p.t h d → p.value μ ν F h d ≤ p.value μ ν F G c + p.ζ ^ 2

variable {μ ν μ' ν' : Law (Run Z V M)} {F G c G' c' h d : Run Z V M → ℝ}

theorem exists_maximizer (μ ν : Law (Run Z V M)) : ∃ h c, Priced p.t h c ∧ 0 ≤ p.value μ ν (fun _ => 1) h c ∧
    ∀ h' c', Priced p.t h' c' → p.value μ ν (fun _ => 1) h' c' ≤ p.value μ ν (fun _ => 1) h c + p.ζ ^ 2 / 4 := by
  let values := {v | ∃ h c, Priced p.t h c ∧ p.value μ ν (fun _ => 1) h c = v}
  have zero : p.value μ ν (fun _ => 1) (fun _ => 0) (fun _ => 0) = 0 := by simp [value]
  have bounded : BddAbove values := ⟨1, by
    rintro _ ⟨h, c, priced, rfl⟩
    refine (sub_le_self _ (div_nonneg (ν.ex_nonneg _ fun ω => by simpa using priced.nonneg ω) p.τ_pos.le)).trans
      (μ.ex_le_const fun ω => ?_)
    nlinarith [mul_nonneg p.price_pos.le (priced.cost_nonneg ω), priced.le_one ω]⟩
  have slack : 0 < p.ζ ^ 2 / 4 := by positivity
  obtain ⟨_, ⟨h, c, priced, rfl⟩, near⟩ :=
    exists_lt_of_lt_csSup (s := values) ⟨0, _, _, .reject, zero⟩ (sub_lt_self (sSup values) slack)
  by_cases pos : 0 ≤ p.value μ ν (fun _ => 1) h c
  · exact ⟨h, c, priced, pos, fun h' c' other => by linarith [le_csSup bounded ⟨h', c', other, rfl⟩]⟩
  · exact ⟨_, _, .reject, zero.ge, fun h' c' other => by linarith [le_csSup bounded ⟨h', c', other, rfl⟩]⟩

/-- **The price makes the choice local.** If `h` did better than `G` within `F`, one could check for `F` and switch to `h`
there, at a cost of only `B` more queries. -/
theorem value_branch (hF : Test p.t p.B F) :
    p.value μ ν (fun _ => 1) G c + (p.value μ ν F h d - p.value μ ν F G c) - p.ζ ^ 2 / 4 ≤
      p.value μ ν (fun _ => 1) (fun ω => F ω * h ω + (1 - F ω) * G ω) fun ω => p.B + (F ω * d ω + (1 - F ω) * c ω) := by
  have cheap : p.price * p.B ≤ p.ζ ^ 2 / 4 := by
    rw [price, one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith [p.S_large]
  have linear : (ν.ex fun ω => 1 * (F ω * h ω + (1 - F ω) * G ω)) =
      ν.ex fun ω => 1 * G ω + (F ω * h ω - F ω * G ω) := ν.ex_congr fun ω => by ring
  have concave : (μ.ex fun ω => 1 * (G ω - G ω ^ 2 / 2 - p.price * c ω) +
      (F ω * (h ω - h ω ^ 2 / 2 - p.price * d ω) - F ω * (G ω - G ω ^ 2 / 2 - p.price * c ω)) - p.ζ ^ 2 / 4) ≤
      μ.ex fun ω => 1 * ((F ω * h ω + (1 - F ω) * G ω) - (F ω * h ω + (1 - F ω) * G ω) ^ 2 / 2 -
        p.price * (p.B + (F ω * d ω + (1 - F ω) * c ω))) := μ.ex_mono fun ω => by
    linarith [mul_nonneg (mul_nonneg (hF.nonneg ω) (sub_nonneg.2 (hF.le_one ω))) (sq_nonneg (h ω - G ω))]
  rw [Law.ex_add, Law.ex_sub] at linear
  rw [Law.ex_sub, Law.ex_add, Law.ex_sub, Law.ex_const] at concave
  simp only [value, linear, add_div, sub_div]
  linarith

variable [Finite V]

/-- The best algorithm asks few queries on average, so cutting it off after `S` queries costs little. -/
theorem exists_nearlyBest (μ ν : Law (Run Z V M)) : ∃ G c, p.NearlyBest μ ν G c := by
  obtain ⟨h₀, c₀, priced₀, nonneg, best⟩ := p.exists_maximizer μ ν
  obtain ⟨G, c, priced, test, test_cost, near⟩ := priced₀.cutOff p.S_pos
  have thrifty : p.price * μ.ex c₀ + ν.ex h₀ / p.τ ≤ 1 / 2 := by
    have : (μ.ex fun ω => h₀ ω - h₀ ω ^ 2 / 2) ≤ 1 / 2 := μ.ex_le_const fun ω => by linarith [sq_nonneg (h₀ ω - 1)]
    simp only [value, one_mul] at nonneg
    rw [Law.ex_sub, Law.ex_const_mul] at nonneg
    linarith
  have queries := mul_nonneg p.price_pos.le (μ.ex_nonneg _ priced₀.cost_nonneg)
  have accepts := div_nonneg (ν.ex_nonneg _ priced₀.nonneg) p.τ_pos.le
  refine ⟨G, c, priced, test, test_cost, (ν.ex_mono fun ω => (near ω).1).trans ((div_le_one p.τ_pos).1 (by linarith)),
    fun {F h d} hF other => ?_⟩
  have switch := (p.value_branch hF).trans (best _ _ (.branch hF other priced₀))
  suffices p.value μ ν F h₀ c₀ ≤ p.value μ ν F G c + p.ζ ^ 2 * (p.price * μ.ex c₀) by
    linarith [mul_le_mul_of_nonneg_left (show p.price * μ.ex c₀ ≤ 1 / 2 by linarith) (sq_nonneg p.ζ)]
  rw [value, value, sub_add_eq_add_sub, ← Law.ex_const_mul, ← Law.ex_const_mul, ← Law.ex_add]
  refine sub_le_sub (μ.ex_mono fun ω => ?_) (by gcongr with ω; exacts [hF.nonneg ω, (near ω).1])
  obtain ⟨le, ge, cheaper⟩ := near ω
  have loss : h₀ ω - h₀ ω ^ 2 / 2 - p.price * c₀ ω ≤ G ω - G ω ^ 2 / 2 - p.price * c ω + c₀ ω / p.S := by
    linarith [pow_le_pow_left₀ (test.nonneg ω) le 2, mul_le_mul_of_nonneg_left cheaper p.price_pos.le]
  rw [← div_S]
  linarith [mul_le_mul_of_nonneg_left loss (hF.nonneg ω),
    mul_le_mul_of_nonneg_right (hF.le_one ω) (show 0 ≤ c₀ ω / p.S by linarith)]

/-- The objective of a test is itself measured by tests, so it is nearly the same for distributions that look alike. -/
theorem abs_value_sub_le (alikeμ : AlikeOn F p.t (p.S + p.S) (p.ζ ^ 4) μ μ') (alikeν : AlikeOn F p.t (p.S + p.S) (p.ζ ^ 4) ν ν')
    (test : Test p.t p.S h) (cost : Test p.t p.S fun ω => d ω / p.S) :
    |p.value μ ν F h d - p.value μ' ν' F h d| ≤ 3 * p.ζ ^ 2 := by
  have split (μ ν : Law (Run Z V M)) : p.value μ ν F h d = (μ.ex fun ω => F ω * (h ω * (1 - h ω * (1 / 2)))) -
      (μ.ex fun ω => F ω * (d ω / p.S)) / p.ζ ^ 2 - (ν.ex fun ω => F ω * h ω) / p.τ := by
    rw [value, ← μ.ex_div_const, ← μ.ex_sub]
    congr 1
    exact μ.ex_congr fun ω => by rw [div_S]; field_simp
  have scaled {x y q : ℝ} (close : |x - y| ≤ p.ζ ^ 4) (le : p.ζ ^ 2 ≤ q) : |x / q - y / q| ≤ p.ζ ^ 2 :=
    calc |x / q - y / q| = |x - y| / |q| := by rw [← sub_div, abs_div]
      _ ≤ p.ζ ^ 4 / p.ζ ^ 2 := by gcongr; exact le.trans (le_abs_self q)
      _ = p.ζ ^ 2 := by field_simp
  have small : p.ζ ^ 2 ≤ p.τ := by nlinarith [p.ζ_pos, p.ζ_le, p.τ_le]
  have first := scaled (alikeμ _ (test.mul (test.mul (Test.const (s := 0) (c := 1 / 2) (by norm_num) (by norm_num))).one_sub))
    (small.trans p.τ_le)
  have second := scaled (alikeμ _ (cost.mono le_rfl (by omega))) le_rfl
  have third := scaled (alikeν _ (test.mono le_rfl (by omega))) small
  rw [split, split]
  simp only [abs_le, div_one] at first second third ⊢
  constructor <;> linarith

/-! ## The chosen test -/

/-- The test for runs that are much less likely under `ν` than under `μ`. -/
def chosen (μ ν : Law (Run Z V M)) : Run Z V M → ℝ := (p.exists_nearlyBest μ ν).choose

theorem chosen_nearlyBest (μ ν : Law (Run Z V M)) : ∃ c, p.NearlyBest μ ν (p.chosen μ ν) c :=
  (p.exists_nearlyBest μ ν).choose_spec

theorem test_chosen (μ ν : Law (Run Z V M)) : Test p.t p.S (p.chosen μ ν) := (p.chosen_nearlyBest μ ν).choose_spec.test

/-- **Lemma 8.9(i).** The test rarely accepts under `ν`. -/
theorem chosen_rare (μ ν : Law (Run Z V M)) : ν.ex (p.chosen μ ν) ≤ p.τ := (p.chosen_nearlyBest μ ν).choose_spec.rare

omit [Finite V] in
private theorem sq_ex_le {t s : ℕ} (hF : Test t s F) (μ : Law (Run Z V M)) (φ : Run Z V M → ℝ) :
    (μ.ex fun ω => F ω * φ ω) ^ 2 ≤ μ.ex fun ω => F ω * φ ω ^ 2 :=
  (μ.ex_sq_le _).trans (μ.ex_mono fun ω => by
    linarith [mul_nonneg (mul_nonneg (hF.nonneg ω) (sub_nonneg.2 (hF.le_one ω))) (sq_nonneg (φ ω))])

/-- **Lemma 8.9(ii).** Under `μ`, it catches every cheap event that is very rare under `ν`, because there it would pay to
accept outright. -/
theorem chosen_catches (μ ν : Law (Run Z V M)) (hF : Test p.t p.B F) :
    (μ.ex fun ω => F ω * (1 - p.chosen μ ν ω)) ^ 2 ≤ 2 * (ν.ex F / p.τ) + 2 * p.ζ ^ 2 := by
  obtain ⟨c, hG⟩ := p.chosen_nearlyBest μ ν
  generalize p.chosen μ ν = G at hG
  have best := hG.best hF .accept
  have gain : (μ.ex fun ω => F ω * (G ω - G ω ^ 2 / 2 - p.price * c ω) + F ω * (1 - G ω) ^ 2 / 2) ≤
      μ.ex fun ω => F ω * (1 - 1 ^ 2 / 2 - p.price * 0) := μ.ex_mono fun ω => by
    linarith [mul_nonneg (hF.nonneg ω) (mul_nonneg p.price_pos.le (hG.priced.cost_nonneg ω))]
  rw [Law.ex_add, Law.ex_div_const] at gain
  simp only [value, mul_one] at best
  linarith [sq_ex_le hF μ fun ω => 1 - G ω,
    div_nonneg (ν.ex_nonneg (fun ω => F ω * G ω) fun ω => mul_nonneg (hF.nonneg ω) (hG.test.nonneg ω)) p.τ_pos.le]

/-- **Lemma 8.9(iii). The square makes the choice stable.** Within a cheap event, the test depends only on how the two
distributions look there. -/
theorem chosen_stable (hF : Test p.t p.B F) (alikeμ : AlikeOn F p.t (p.S + p.S) (p.ζ ^ 4) μ μ')
    (alikeν : AlikeOn F p.t (p.S + p.S) (p.ζ ^ 4) ν ν') :
    (μ.ex fun ω => F ω * |p.chosen μ ν ω - p.chosen μ' ν' ω|) ≤ 6 * p.ζ := by
  obtain ⟨c, hG⟩ := p.chosen_nearlyBest μ ν
  obtain ⟨c', hG'⟩ := p.chosen_nearlyBest μ' ν'
  generalize p.chosen μ ν = G at hG
  generalize p.chosen μ' ν' = G' at hG'
  let mid (g g' : Run Z V M → ℝ) (ω : Run Z V M) := (g ω + g' ω) / 2
  have toss {g g'} (test : Test p.t p.S g) (test' : Test p.t p.S g') : Test p.t p.S (mid g g') :=
    (Test.mix (unif Bool) (g := fun b => if b then g' else g) fun b => by cases b <;> simpa).congr
      fun ω => by simp [ex_unif_bool, mid]
  have priced : Priced p.t (mid G G') (mid c c') := by
    obtain ⟨T, e⟩ := Priced.branch (Test.const (s := 0) (c := 1 / 2) (by norm_num) (by norm_num)) hG.priced hG'.priced
    simp only [Nat.cast_zero] at e
    exact ⟨T, fun ω => ⟨by simp only [mid]; linarith [(e ω).1], by simp only [mid]; linarith [(e ω).2]⟩⟩
  have concave : p.value μ ν F (mid G G') (mid c c') =
      (p.value μ ν F G c + p.value μ ν F G' c') / 2 + (μ.ex fun ω => F ω * |G ω - G' ω| ^ 2) / 8 := by
    have first : (μ.ex fun ω => F ω * (mid G G' ω - mid G G' ω ^ 2 / 2 - p.price * mid c c' ω)) =
        μ.ex fun ω => (F ω * (G ω - G ω ^ 2 / 2 - p.price * c ω) + F ω * (G' ω - G' ω ^ 2 / 2 - p.price * c' ω)) / 2 +
          F ω * |G ω - G' ω| ^ 2 / 8 := μ.ex_congr fun ω => by simp only [mid, sq_abs]; ring
    have second : (ν.ex fun ω => F ω * mid G G' ω) = ν.ex fun ω => (F ω * G ω + F ω * G' ω) / 2 :=
      ν.ex_congr fun ω => by simp only [mid]; ring
    simp only [value, first, second, Law.ex_add, Law.ex_div_const]
    ring
  have same := abs_le.1 (p.abs_value_sub_le alikeμ alikeν hG'.test hG'.test_cost)
  have same_mid := abs_le.1 (p.abs_value_sub_le (d := mid c c') alikeμ alikeν (toss hG.test hG'.test)
    ((toss hG.test_cost hG'.test_cost).congr fun ω => by simp only [mid]; ring))
  refine le_of_sq_le_sq ((sq_ex_le hF μ _).trans ?_) (by positivity)
  linarith [hG.best hF priced, hG'.best hF priced, same.1, same_mid.2, sq_nonneg p.ζ]

end Choice
end SemiHonest.Deterministic
