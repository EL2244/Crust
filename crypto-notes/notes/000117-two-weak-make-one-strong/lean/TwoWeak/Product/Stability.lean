import TwoWeak.Background.Factors
import TwoWeak.Background.Mean
import Shared.LinearAlgebra.Estimates

/-!
# The uniform reduction, at one block length

The paper's uniform reduction estimates the mean acceptance probability `p̄` by simulating a uniform oracle, which for unitaries
takes an approximate design. The reduction here never learns `p̄`. It uses two tests, which only run the given distinguisher on
products of the oracle and of random members.

Call an element *stable* if multiplying it by random members, on both sides, hardly changes its acceptance probability. By
concentration, almost every element is stable. Stability can be tested, so a member is stable with probability at least `1 - ε`.
Then, except with probability `εᵐ`, a product has a stable factor, and is accepted about as often as that factor.

It remains to see that a stable member `h` is accepted with probability close to `p̄`. The second test asks whether multiplying
stable members by the oracle `g` changes their acceptance probabilities. If `g` is a member, it does not. If `g` is uniform, it
changes them to `p̄`. Unless they are close to `p̄` already, this test has an advantage close to one.
-/

noncomputable section
namespace TwoWeak.Stability
open Set

/-! ## The chance that `k` trials all fail -/

section Trials
variable {x y : ℝ}

theorem one_sub_pow_mem (hx : x ∈ Icc 0 1) (k : ℕ) : (1 - x) ^ k ∈ Icc 0 1 :=
  ⟨pow_nonneg (sub_nonneg.2 hx.2) k, pow_le_one₀ (sub_nonneg.2 hx.2) (sub_le_self 1 hx.1)⟩

theorem pow_le_pow_add {e : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) (nonneg : 0 ≤ e) (le : x ≤ y + e) (k : ℕ) :
    x ^ k ≤ y ^ k + k * e := by
  obtain below | above := le_total x y
  · exact le_add_of_le_of_nonneg (pow_le_pow_left₀ hx.1 below k) (by positivity)
  · calc x ^ k ≤ y ^ k + k * x ^ (k - 1) * (x - y) := by linarith [Real.pow_sub_pow_le_mul hy.1 above k]
      _ ≤ y ^ k + k * 1 * e := by gcongr; exacts [pow_le_one₀ hx.1 hx.2, by linarith]
      _ = _ := by rw [mul_one]

theorem one_sub_pow_mul_le (hx : x ∈ Icc 0 1) (k : ℕ) : (1 - x) ^ k * (k * x) ≤ 1 := by
  have nonneg := mul_nonneg k.cast_nonneg hx.1
  grw [Real.one_sub_pow_le_inv hx.1 hx.2 k]
  exact inv_mul_le_one_of_le₀ (by linarith) (by linarith)

theorem abs_sub_mem (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) : |x - y| ∈ Icc 0 1 :=
  ⟨abs_nonneg _, abs_sub_le_of_nonneg_of_le hx.1 hx.2 hy.1 hy.2⟩

theorem ex_mem {α : Type} (μ : Law α) {f : α → ℝ} (h : ∀ a, f a ∈ Icc 0 1) : μ.ex f ∈ Icc 0 1 :=
  ⟨μ.ex_nonneg f fun a => (h a).1, μ.ex_le_const fun a => (h a).2⟩

theorem ex_mul_mem {α : Type} (μ : Law α) {w f : α → ℝ} (hw : ∀ a, w a ∈ Icc 0 1) (hf : ∀ a, f a ∈ Icc 0 1) :
    (μ.ex fun a => w a * f a) ∈ Icc 0 1 :=
  ex_mem μ fun a => unitInterval.mul_mem (hw a) (hf a)

end Trials

variable {G : Type} [Group G] {μ ω : Law G} {p w : G → ℝ} {m : ℕ}

/-! ## One good factor is enough -/

/-- Each factor `h` is good with probability `w h`. If `f` is small on average whenever a given factor is good, then it is small
unless no factor is good. -/
theorem ex_power_le (hw : ∀ h, w h ∈ Icc 0 1) {θ : ℝ} : ∀ (m : ℕ) {f : G → ℝ} {B : ℝ}, (∀ g, f g ∈ Icc 0 B) →
    (∀ i j, i + j + 1 = m → (μ.ex fun h => w h * (power μ i).ex fun a => (power μ j).ex fun b => f (a * h * b)) ≤ θ) →
    (power μ m).ex f ≤ B * (1 - μ.ex w) ^ m + m * θ
  | 0, f, B, bounded, _ => by simpa using (bounded 1).2
  | m + 1, f, B, bounded, small => by
    have first := small 0 m (by omega)
    have others := ex_power_le hw (θ := θ) m (f := fun x => μ.ex fun g => (1 - w g) * f (g * x)) (B := (1 - μ.ex w) * B)
      (fun x => ⟨μ.ex_nonneg _ fun g => mul_nonneg (Icc.one_sub_mem (hw g)).1 (bounded _).1,
        (μ.ex_mono fun g => mul_le_mul_of_nonneg_left (bounded (g * x)).2 (Icc.one_sub_mem (hw g)).1).trans_eq
          (by rw [μ.ex_mul_const, μ.ex_sub, μ.ex_const])⟩)
      fun i j total => le_trans (μ.ex_mono fun h => mul_le_mul_of_nonneg_left (by
        rw [ex_power_succ, μ.ex_comm]
        refine Law.ex_mono _ fun a => (Law.ex_comm _ μ _).trans_le (μ.ex_mono fun g => Law.ex_mono _ fun b => ?_)
        simpa only [mul_assoc] using mul_le_of_le_one_left (bounded (g * (a * h * b))).1 (Icc.one_sub_mem (hw g)).2) (hw h).1)
        (small (i + 1) j (by omega))
    rw [Law.ex_comm _ μ] at others
    simp only [sub_mul, one_mul, Law.ex_sub, Law.ex_const_mul, ex_power_zero] at first others
    rw [ex_power_succ, pow_succ, Nat.cast_succ]
    linarith

/-! ## The two tests -/

/-- How far the acceptance probability of `g` moves when `g` is multiplied on both sides by random words, drawn from `ω`. -/
def instability (ω : Law G) (p : G → ℝ) (g : G) : ℝ := ω.ex fun a => ω.ex fun b => |p (a * g * b) - p g|

/-- The first test: `k` trials find no sign that `g` is unstable. -/
def stable (ω : Law G) (p : G → ℝ) (k : ℕ) (g : G) : ℝ := (1 - instability ω p g) ^ k

/-- How far multiplying by `g` moves the acceptance probability of a member `h` that passes the test `w`. -/
def disturbance (μ : Law G) (p w : G → ℝ) (g : G) : ℝ := μ.ex fun h => w h * |p (h * g) - p h|

/-- The second test: `k` trials find no sign that `g` disturbs the members that pass the test `w`. -/
def quiet (μ : Law G) (p w : G → ℝ) (k : ℕ) (g : G) : ℝ := (1 - disturbance μ p w g) ^ k

/-- The test `w` passes only stable elements: the chance of passing, times the distance by which up to `m` random members on each
side move the acceptance probability, is at most `θ`. -/
structure IsSteady (μ : Law G) (p : G → ℝ) (m : ℕ) (θ : ℝ) (w : G → ℝ) : Prop where
  mem : ∀ h, w h ∈ Icc 0 1
  moves : ∀ i ≤ m, ∀ j ≤ m, ∀ h, (w h * (power μ i).ex fun a => (power μ j).ex fun b => |p (a * h * b) - p h|) ≤ θ

section Continuity
variable [TopologicalSpace G] [ContinuousMul G] (continuous : Continuous p)
include continuous

theorem continuous_instability : Continuous (instability ω p) :=
  continuous_ex ω fun a => continuous_ex ω fun b => by fun_prop

theorem continuous_stable (k : ℕ) : Continuous (stable ω p k) := (continuous_const.sub (continuous_instability continuous)).pow k

theorem continuous_quiet (k : ℕ) : Continuous (quiet μ p w k) :=
  (continuous_const.sub <| continuous_ex μ fun _ => by fun_prop).pow k

end Continuity

/-! ## What passing the first test gives -/

variable (range : ∀ g, p g ∈ Icc 0 1)
include range

theorem instability_mem (g : G) : instability ω p g ∈ Icc 0 1 :=
  ex_mem ω fun _ => ex_mem ω fun _ => abs_sub_mem (range _) (range _)

/-- An element that passes the first test is stable under products of up to `m` members, if `ω` draws them often enough. -/
theorem isSteady_stable {L k : ℕ} (words : ∀ i ≤ m, ∀ f : G → ℝ, (∀ g, 0 ≤ f g) → (power μ i).ex f ≤ L * ω.ex f) (pos : 0 < k) :
    IsSteady μ p m (1 / k) (stable ω p (L ^ 2 * k)) := by
  refine ⟨fun h => one_sub_pow_mem (instability_mem range h) _, fun i hi j hj h => ?_⟩
  have covered : ((power μ i).ex fun a => (power μ j).ex fun b => |p (a * h * b) - p h|) ≤ L * (L * instability ω p h) := by
    rw [instability, ← ω.ex_const_mul]
    exact (Law.ex_mono _ fun a => words j hj _ fun _ => abs_nonneg _).trans
      (words i hi _ fun _ => mul_nonneg L.cast_nonneg (ω.ex_nonneg _ fun _ => abs_nonneg _))
  refine (mul_le_mul_of_nonneg_left covered (one_sub_pow_mem (instability_mem range h) _).1).trans ?_
  rw [le_div_iff₀ (Nat.cast_pos.2 pos)]
  exact le_of_eq_of_le (by push_cast; ring) (one_sub_pow_mul_le (instability_mem (ω := ω) range h) (L ^ 2 * k))

/-- Members pass the second test. -/
theorem IsSteady.le_ex_quiet {θ : ℝ} (steady : IsSteady μ p m θ w) (factors : 0 < m) (k : ℕ) :
    1 - k * θ ≤ μ.ex (quiet μ p w k) := by
  have undisturbed : μ.ex (disturbance μ p w) ≤ θ := (μ.ex_comm μ _).trans_le <| μ.ex_le_const fun h => by
    simpa [ex_power_succ, Law.ex_const_mul] using steady.moves 0 (Nat.zero_le m) 1 factors h
  calc 1 - k * θ ≤ 1 - k * μ.ex (disturbance μ p w) := by gcongr
    _ = μ.ex fun g => 1 - k * disturbance μ p w g := by rw [μ.ex_sub, μ.ex_const, μ.ex_const_mul]
    _ ≤ _ := μ.ex_mono fun g => Real.one_sub_mul_le_one_sub_pow
      ((ex_mul_mem μ steady.mem fun h => abs_sub_mem (range _) (range h)).2.trans one_le_two) _

/-- A product with a stable factor is accepted about as often as that factor. So if the stable members are accepted with
probability close to `c`, then so is the product, unless no factor is stable. -/
theorem IsSteady.abs_ex_power_sub_le {θ c : ℝ} (steady : IsSteady μ p m θ w) (hc : c ∈ Icc 0 1) :
    |(power μ m).ex p - c| ≤ (1 - μ.ex w) ^ m + m * (θ + μ.ex fun h => w h * |p h - c|) := by
  have product := ex_power_le (μ := μ) steady.mem (θ := θ + μ.ex fun h => w h * |p h - c|) m (fun g => abs_sub_mem (range g) hc)
    fun i j total => by
      rw [← μ.ex_const θ, ← μ.ex_add]
      refine μ.ex_mono fun h => ?_
      have triangle := mul_le_mul_of_nonneg_left
        ((power μ i).ex_mono fun a => (power μ j).ex_mono fun b => abs_sub_le (p (a * h * b)) (p h) c) (steady.mem h).1
      simp only [Law.ex_add, Law.ex_const] at triangle
      linarith [steady.moves i (by omega) j (by omega) h]
  have jensen := (power μ m).abs_ex_le fun g => p g - c
  rw [Law.ex_sub, Law.ex_const] at jensen
  linarith

/-! ## The two tests on a uniform element -/

variable [TopologicalSpace G] [ContinuousMul G] {E : Mean G} (hE : IsInvariantMean E) (continuous : Continuous p)
include hE continuous

omit [ContinuousMul G] in
theorem mean_mem : E p ∈ Icc 0 1 := ⟨hE.const_le continuous fun g => (range g).1, hE.le_const continuous fun g => (range g).2⟩

/-- A uniform element passes the first test, if the acceptance probability is concentrated. -/
theorem le_mean_stable (k : ℕ) : 1 - k * (2 * E fun g => |p g - E p|) ≤ E (stable ω p k) := by
  have off : Continuous fun g => |p g - E p| := by fun_prop
  have change (a b : G) : Continuous fun g => |p (a * g * b) - p g| := by fun_prop
  have small : E (instability ω p) ≤ 2 * E fun g => |p g - E p| := by
    refine (hE.ex_comm ω fun a => continuous_ex ω (change a)).trans_le (ω.ex_le_const fun a => ?_)
    refine (hE.ex_comm ω (change a)).trans_le (ω.ex_le_const fun b => ?_)
    have off' : Continuous fun g => |p (a * g * b) - E p| := by fun_prop
    refine (hE.mono (f' := fun g => |p (a * g * b) - E p| + |p g - E p|) (change a b) (off'.add off) fun g => ?_).trans_eq ?_
    · exact abs_sub_comm (p g) (E p) ▸ abs_sub_le _ _ _
    · rw [hE.add off' off, hE.invariant off, two_mul]
  have scaled : Continuous fun g => k * instability ω p g := continuous_const.mul (continuous_instability continuous)
  refine le_trans ?_ (hE.mono (f := fun g => 1 - k * instability ω p g) (continuous_const.sub scaled)
    (continuous_stable continuous k) fun g => Real.one_sub_mul_le_one_sub_pow ((instability_mem range g).2.trans one_le_two) k)
  rw [hE.sub continuous_const scaled, hE.const, hE.const_mul]
  gcongr

/-- A uniform element fails the second test, unless the members that pass `w` are accepted with probability close to `p̄`. -/
theorem mean_quiet_le (hw : ∀ h, w h ∈ Icc 0 1) (k : ℕ) :
    E (quiet μ p w k) ≤ (1 - μ.ex fun h => w h * |p h - E p|) ^ k + k * E fun g => |p g - E p| := by
  have each (g : G) :
      quiet μ p w k g ≤ (1 - μ.ex fun h => w h * |p h - E p|) ^ k + k * μ.ex fun h => |p (h * g) - E p| := by
    refine pow_le_pow_add (Icc.one_sub_mem (ex_mul_mem μ hw fun h => abs_sub_mem (range _) (range h)))
      (Icc.one_sub_mem (ex_mul_mem μ hw fun h => abs_sub_mem (range h) (mean_mem range hE continuous)))
      (μ.ex_nonneg _ fun _ => abs_nonneg _) ?_ k
    have triangle (h : G) : w h * |p h - E p| ≤ w h * |p (h * g) - p h| + |p (h * g) - E p| := by
      have := mul_le_mul_of_nonneg_left (abs_sub_le (p h) (p (h * g)) (E p)) (hw h).1
      rw [abs_sub_comm (p h) (p (h * g))] at this
      linarith [mul_le_of_le_one_left (abs_nonneg (p (h * g) - E p)) (hw h).2]
    linarith [(μ.ex_mono triangle).trans_eq (μ.ex_add _ _)]
  have off (h : G) : Continuous fun g => |p (h * g) - E p| := by fun_prop
  have error : Continuous fun g => k * μ.ex fun h => |p (h * g) - E p| := continuous_const.mul (continuous_ex μ off)
  have uniform (h : G) : (E fun g => |p (h * g) - E p|) = E fun g => |p g - E p| := by
    simpa only [mul_one] using hE.invariant (f := fun g => |p g - E p|) (by fun_prop) h 1
  refine (hE.mono (continuous_quiet continuous k) (by exact continuous_const.add error) each).trans_eq ?_
  rw [hE.add continuous_const error, hE.const, hE.const_mul, hE.ex_comm μ off]
  simp only [uniform, Law.ex_const]

/-! ## The reduction -/

/-- If the second test has an advantage well below one, then the stable members are accepted with probability close to `p̄`. -/
theorem IsSteady.typical {k : ℕ} (steady : IsSteady μ p m (1 / (k ^ 3 : ℕ)) w) (pos : 0 < k) (factors : 0 < m)
    (concentrated : (E fun g => |p g - E p|) ≤ 1 / (k ^ 3 : ℕ))
    (fooled : μ.ex (quiet μ p w (k ^ 2)) - E (quiet μ p w (k ^ 2)) ≤ 1 - 3 * (1 / k)) :
    (μ.ex fun h => w h * |p h - E p|) ≤ 1 / k := by
  have members := steady.le_ex_quiet range factors (k ^ 2)
  have uniform := mean_quiet_le (μ := μ) range hE continuous steady.mem (k ^ 2)
  have error : (k ^ 2 : ℕ) * (1 / (k ^ 3 : ℕ) : ℝ) = 1 / k := by push_cast; field_simp
  have off := ex_mul_mem μ steady.mem fun h => abs_sub_mem (range h) (mean_mem range hE continuous)
  generalize (μ.ex fun h => w h * |p h - E p|) = x at uniform off ⊢
  have passes : 1 / k ≤ (1 - x) ^ k ^ 2 := by linarith [mul_le_mul_of_nonneg_left concentrated (k ^ 2).cast_nonneg]
  have bound := (mul_le_mul_of_nonneg_right passes (mul_nonneg (k ^ 2).cast_nonneg off.1)).trans (one_sub_pow_mul_le off _)
  exact (le_div_iff₀ (by positivity)).2 (le_of_eq_of_le (by push_cast; field_simp) bound)

/-- **Advantages multiply if the two tests are fooled.** The accuracy is `1 / k`. -/
theorem advantage_power_le {L k : ℕ} {ε : ℝ} (hε : ε ∈ Icc 0 1) (pos : 0 < k) (factors : 0 < m) (hL : 0 < L)
    (words : ∀ i ≤ m, ∀ f : G → ℝ, (∀ g, 0 ≤ f g) → (power μ i).ex f ≤ L * ω.ex f)
    (concentrated : (E fun g => |p g - E p|) ≤ 1 / (2 * L ^ 2 * k ^ 4 : ℕ)) :
    let first := stable ω p (L ^ 2 * k ^ 3)
    let second := quiet μ p first (k ^ 2)
    |μ.ex first - E first| ≤ ε + 1 / k → |μ.ex second - E second| ≤ ε + 1 / k →
    |(power μ m).ex p - E p| ≤ ε ^ m + m * (4 * (1 / k)) := by
  intro first second fooled fooled'
  have mean := mean_mem range hE continuous
  -- If `ε` is close to one, there is nothing to prove.
  obtain large | small := le_or_gt 1 (ε + 4 * (1 / k))
  · exact (abs_sub_mem (ex_mem _ range) mean).2.trans
      ((one_pow m).ge.trans (pow_le_pow_add ⟨zero_le_one, le_rfl⟩ hε (by positivity) large m))
  have steady : IsSteady μ p m (1 / (k ^ 3 : ℕ)) first := isSteady_stable range words (pow_pos pos 3)
  -- Almost every element is stable, so a member is stable with probability almost `1 - ε`.
  have often : 1 - μ.ex first ≤ ε + 2 * (1 / k) := by
    have error : (L ^ 2 * k ^ 3 : ℕ) * (2 * E fun g => |p g - E p|) ≤ 1 / k :=
      calc _ ≤ (L ^ 2 * k ^ 3 : ℕ) * (2 * (1 / (2 * L ^ 2 * k ^ 4 : ℕ) : ℝ)) := by gcongr
        _ = _ := by push_cast; field_simp
    linarith [(abs_le.1 fooled).1, show _ ≤ E first from le_mean_stable range hE continuous _]
  -- A stable member is accepted with probability close to `p̄`.
  have finer : k ^ 3 ≤ 2 * L ^ 2 * k ^ 4 :=
    (Nat.pow_le_pow_right pos (by decide)).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have typical : (μ.ex fun h => first h * |p h - E p|) ≤ 1 / k :=
    steady.typical range hE continuous pos factors (concentrated.trans (by gcongr)) ((abs_le.1 fooled').2.trans (by linarith))
  -- So is a product with a stable factor.
  have cube : k ≤ k ^ 3 := Nat.le_self_pow (by decide) k
  calc _ ≤ _ := steady.abs_ex_power_sub_le range mean
    _ ≤ ε ^ m + m * (2 * (1 / k)) + m * (1 / k + 1 / k) :=
      add_le_add (pow_le_pow_add (Icc.one_sub_mem (ex_mem μ steady.mem)) hε (by positivity) often m) (by gcongr)
    _ = _ := by ring

end TwoWeak.Stability
