import PRFDepth.Score.Strings
import PRFDepth.Distinguisher.Coupling
import PRFDepth.Background.Reductions
/-!
# The distinguisher

The distinguisher accepts a pair if its score is above a threshold that has been drawn for this pair once and for all. This
file draws the oracle and the thresholds up to a length `L`, and shows that on average the distinguisher rejects random
pairs and is useless to a reduction.
-/
noncomputable section
namespace PRFDepth
open Cryptography Filter

/-! ## Random thresholds -/

section
variable {L : ℕ} {V V' : ℝ}

/-- The score `V` is above the threshold `t / (L + 1)`. -/
def passes (t : Fin (L + 1)) (V : ℝ) : Bool := decide ((t.val : ℝ) / (L + 1) < V)

theorem pr_passes (h0 : 0 ≤ V) (h1 : V ≤ 1) : V ≤ (unif (Fin (L + 1))).pr (passes · V = true) ∧
    (unif (Fin (L + 1))).pr (passes · V = true) ≤ V + 1 / (L + 1) := by
  have pos : (0 : ℝ) < L + 1 := by positivity
  have fits : ⌈V * (L + 1)⌉₊ ≤ L + 1 := Nat.ceil_le.2 (by push_cast; exact mul_le_of_le_one_left pos.le h1)
  have count : (unif (Fin (L + 1))).pr (passes · V = true) = ⌈V * (L + 1)⌉₊ / (L + 1) := by
    simp only [passes, decide_eq_true_eq, div_lt_iff₀ pos, ← Nat.lt_ceil]
    rw [pr_unif, Fin.card_filter_val_lt, min_eq_right fits, Fintype.card_fin, Nat.cast_succ]
  rw [count, le_div_iff₀ pos, div_le_iff₀ pos, add_mul, one_div_mul_cancel pos.ne']
  exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩

/-- A threshold separates two scores with a probability of about their distance. -/
theorem pr_separates (h0 : 0 ≤ V) (h1 : V ≤ 1) (h0' : 0 ≤ V') (h1' : V' ≤ 1) :
    ((unif (Fin (L + 1))).pr fun t => passes t V' ≠ passes t V) ≤ |V' - V| + 1 / (L + 1) := by
  wlog le : V ≤ V' generalizing V V'
  · simpa only [ne_comm, abs_sub_comm] using this h0' h1' h0 h1 (le_of_not_ge le)
  have between : ((unif (Fin (L + 1))).pr fun t => passes t V' ≠ passes t V) =
      (unif (Fin (L + 1))).pr (passes · V' = true) - (unif (Fin (L + 1))).pr (passes · V = true) := by
    rw [Law.pr_eq, Law.pr_eq, Law.pr_eq, ← Law.ex_sub]
    refine Law.ex_congr _ fun t => ?_
    have : passes t V = true → passes t V' = true := by simpa [passes] using fun h => h.trans_le le
    revert this
    cases passes t V <;> cases passes t V' <;> simp
  linarith [(pr_passes (L := L) h0 h1).1, (pr_passes (L := L) h0' h1').2, le_abs_self (V' - V)]

theorem eventually_fine {ε : ℝ} (pos : 0 < ε) : ∀ᶠ L : ℕ in atTop, 1 / (L + 1 : ℝ) ≤ ε :=
  tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const pos

end

/-! ## A random oracle with its distinguisher -/

variable {m : ℕ → ℕ} {G : Construction m} {V : ∀ n, Scoring G n}

instance : DecidableEq G.prgGame.Call := Classical.decEq _

theorem exists_randomOracle (m : ℕ → ℕ) (L : ℕ) : ∃ μ : Law (Oracle m), ∀ p : Point, p.1 ≤ L → UniformAt μ p :=
  exists_uniformAt _ (finite_sigma_le Str L)

theorem exists_randomThresholds (G : Construction m) (L : ℕ) :
    ∃ ν : Law (G.prgGame.Call → Fin (L + 1)), ∀ q : G.prgGame.Call, q.length ≤ L → UniformAt ν q :=
  exists_uniformAt _ (G.prgGame.finite_calls L)

/-- The paper's `T_f`, with the threshold `t`. -/
def distinguisher (V : ∀ n, Scoring G n) {L : ℕ} (f : Oracle m) (t : Fin (L + 1)) : G.prgGame.Adversary :=
  fun n u => passes t ((V n).value f u)

/-- The pair `(f, T_f)`, with the oracle and the thresholds uniform and independent up to the length `L`. -/
def randomPair (V : ∀ n, Scoring G n) (L : ℕ) : Law (Oracle m × G.prgGame.Adversary) :=
  ((exists_randomOracle m L).choose.prod (exists_randomThresholds G L).choose).map fun (f, τ) =>
    (f, withCoins (distinguisher V f) τ)

/-- `T` accepts every output of the construction. -/
def Construction.AcceptsOutputs (G : Construction m) (f : Oracle m) (T : G.prgGame.Adversary) : Prop :=
  ∀ n seed c, T n (c, G.eval n f seed c) = true

/-- The probability that `T` accepts a uniform pair. -/
def acceptance (T : G.prgGame.Adversary) (n : ℕ) : ℝ := (unif _).pr (T n · = true)

theorem randomPair_acceptsOutputs {L : ℕ} {p} (hp : p ∈ (randomPair V L).support) : G.AcceptsOutputs p.1 p.2 := by
  obtain ⟨⟨f, τ⟩, -, rfl⟩ := Law.mem_support_map.1 hp
  intro n seed c
  simp only [withCoins, distinguisher, Scoring.true_output, passes, decide_eq_true_eq]
  exact (div_lt_one (by positivity)).2 (by exact_mod_cast Fin.isLt _)

/-- **Random pairs are rejected**, on average. -/
theorem ex_acceptance_le {n : ℕ} {δ : ℝ} (sound : (V n).Sound δ) (pos : 0 < δ) :
    ∀ᶠ L in atTop, ((randomPair V L).ex fun p => acceptance p.2 n) ≤ 2 * δ := by
  filter_upwards [eventually_fine pos, eventually_ge_atTop n] with L fine large
  refine (exists_randomOracle m L).choose.ex_le_const fun f => ?_
  calc _ = (unif _).ex fun u => (exists_randomThresholds G L).choose.pr fun τ =>
        passes (τ (.adversary n u)) ((V n).value f u) = true := (exists_randomThresholds G L).choose.ex_comm ..
    _ = (unif _).ex fun u => (unif (Fin (L + 1))).pr (passes · ((V n).value f u) = true) := Law.ex_congr _ fun u => by
        rw [pr_eq_ex_indicator, pr_eq_ex_indicator, (exists_randomThresholds G L).choose_spec (.adversary n u) large]
        simp only [Function.update_self, Law.ex_const]
    _ ≤ (unif _).ex fun u => (V n).value f u + 1 / (L + 1) :=
        Law.ex_mono _ fun u => (pr_passes ((V n).nonneg f u) ((V n).le_one f u)).2
    _ ≤ 2 * δ := by rw [Law.ex_add, Law.ex_const]; linarith [sound f]

/-- At the length `k`, the reduction makes `S` calls and asks only about scores that a challenge moves by at most `β`. -/
def Blind (V : ∀ n, Scoring G n) (R : Reduction G.prgGame (pseudorandomness m)) (k S : ℕ) (β : ℝ) : Prop :=
  1 / 2 ^ k ≤ β ∧ ∃ L, R.Within k S fun q => q.length ≤ L ∧ ∀ n u, q = .adversary n u → (V n).StableAt k β

/-- **The reduction learns nothing**, on average. -/
theorem ex_advantage_sq_le {R : Reduction G.prgGame (pseudorandomness m)} {k S : ℕ} {β : ℝ} (blind : Blind V R k S β) :
    ∀ᶠ L in atTop, ((randomPair V L).ex fun p => R.advantage p.1 p.2 k ^ 2) ≤ 4 * ((2 * S + 1) * β) := by
  obtain ⟨guess, L₀, within⟩ := blind
  have pos : 0 < β := lt_of_lt_of_le (by positivity) guess
  filter_upwards [eventually_fine pos, eventually_ge_atTop k, eventually_ge_atTop L₀] with L fine hk hL
  have H : RarelyNotices (distinguisher V) (exists_randomOracle m L).choose (exists_randomThresholds G L).choose k
      (fun q => q.length ≤ L ∧ ∀ n u, q = .adversary n u → (V n).StableAt k β) (2 * β) :=
    { finite := (G.prgGame.finite_calls L).subset fun _ => And.left
      oracle := fun z => (exists_randomOracle m L).choose_spec _ hk
      coins := fun q hq => (exists_randomThresholds G L).choose_spec q hq.1
      guess := by linarith
      rare := fun f y n u hq => by
        refine (Law.ex_mono _ fun z =>
          pr_separates ((V n).nonneg _ u) ((V n).le_one _ u) ((V n).nonneg _ u) ((V n).le_one _ u)).trans ?_
        rw [Law.ex_add, Law.ex_const]
        linarith [hq.2 n u rfl f y u] }
  exact (coupling H (fun z => ⟨hk, nofun⟩) (R := R) fun c y =>
    (within c y).mono le_rfl le_rfl fun q hq => ⟨hq.1.trans hL, hq.2⟩).2.trans_eq (by ring)

end PRFDepth
