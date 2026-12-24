import PerfectCorrectness.Hardness.SizeBounds
import PerfectCorrectness.Parameters
import Shared.Cryptography.OneWay.Generator

/-!
# The hard function is an attack (Sections 2.2 and 9.1)

Security is used twice. In miniature, with keys of `k = √(log n)` bits, the honest parties can try all the keys, and yet no
circuit of size `s(k)` can do what they do. So full-size keys may have about `s(k)` bits, and these resist circuits of size
about `s(s(k))`, which is more than every polynomial in `n`.

The paper's miniature is the map from a key to the first `k + 1` values of the pseudorandom function. All that matters is
that this map is a pseudorandom generator, so here it is any generator that adds one bit.
-/

noncomputable section
namespace PerfectCorrectness
open Complexity Cryptography Filter Shared

/-- The brute-force attack on a generator: does any key give the string `y`? -/
def bruteForce {k : ℕ} (G : Str k → Str (k + 1)) (y : Str (k + 1)) : F2 := if ∃ key, G key = y then 1 else 0

/-- **Lemma 9.2.** The attack accepts every output of the generator and at most half of all strings, so it has no small
circuit. -/
theorem bruteForce_hard {k S : ℕ} {ε : ℝ} {G : Str k → Str (k + 1)} (secure : Pseudorandom (law G) S ε) (small : ε < 1 / 2) :
    ¬HasCirc (bruteForce G) S := fun circuit => by
  have accepts (y) : bruteForce G y = 1 ↔ ∃ key, y = G key := by simp [bruteForce, eq_comm (b := y)]
  have always : ((law G).pr fun y => bruteForce G y = 1) = 1 := by simp [accepts]
  have half : ((unif _).pr fun y => bruteForce G y = 1) ≤ 1 / 2 := by
    simp only [accepts]
    refine (Law.pr_exists_le_card_mul_const _ fun key => (mass_unif (G key)).le).trans (le_of_eq ?_)
    simp [pow_succ, field]
  have close := (abs_le.1 (secure _ circuit)).2
  linarith

/-- The length of the miniature's keys. -/
def miniature (n : ℕ) : ℕ := (Nat.log 2 n).sqrt

theorem tendsto_miniature : Tendsto miniature atTop atTop := Nat.tendsto_sqrt_atTop.comp (Nat.tendsto_log_atTop one_lt_two)

/-- The honest parties have time for `2 ^ O(k²)` steps. -/
theorem polyBounded_miniature : PolyBounded fun n => 2 ^ (miniature n + 1) ^ 2 :=
  .const_pow 2 3 fun n => by
    have square : miniature n * miniature n ≤ Nat.log 2 n := Nat.sqrt_le _
    have := Nat.le_mul_self (miniature n)
    linarith

/-- No attacker has time for `2 ^ k³` steps. -/
theorem pow_le_miniature (d : ℕ) : ∀ᶠ n in atTop, n ^ d ≤ 2 ^ miniature n ^ 3 := by
  filter_upwards [tendsto_miniature.eventually (eventually_gt_atTop (4 * d))] with n large
  have log : Nat.log 2 n < 2 * miniature n * (2 * miniature n) :=
    (Nat.lt_succ_sqrt _).trans_le (Nat.mul_self_le_mul_self (show miniature n + 1 ≤ _ by omega))
  calc n ^ d ≤ (2 ^ (2 * miniature n * (2 * miniature n))) ^ d :=
        Nat.pow_le_pow_left (Nat.lt_pow_of_log_lt one_lt_two log).le d
    _ = 2 ^ (miniature n ^ 2 * (4 * d)) := by rw [← pow_mul]; congr 1; ring
    _ ≤ 2 ^ miniature n ^ 3 := Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ large.le)

variable {s : ℕ → ℕ} {c : ℕ}

/-- Keys of `s_c(k)` bits withstand every polynomial in `n`. This is where `s` must be super-half-exponential. -/
theorem SuperHalfExponential.short_keys_secure (h : SuperHalfExponential s) (hs : Monotone s) (hc : c ≠ 0)
    {P : ℕ → ℕ → ℝ → Prop} (secure : UpToLoss s P) (hP : Monotonic P) :
    Polynomially fun n => P (afterLoss s c (miniature n)) := fun d => by
  obtain ⟨u, hu, secure⟩ := secure
  have long : Tendsto (afterLoss s c) atTop atTop := tendsto_atTop_mono' _ (h.le_afterLoss hs hc) tendsto_id
  filter_upwards [(long.comp tendsto_miniature).eventually secure, pow_le_miniature d, eventually_gt_atTop 0,
    tendsto_miniature.eventually (h.two_pow_le_twice hs (mul_ne_zero hu hc) three_ne_zero)] with n secure attacker pos twice
  refine hP.of_le secure (Nat.pow_pos pos) (attacker.trans (twice.trans (afterLoss_mul_le hs hu hc ?_)))
  rw [mul_comm]
  exact (afterLoss_mul_le hs hc hu (Nat.le_self_pow hu _)).trans (Nat.le_self_pow hc _)

/-- **A super-half-exponentially secure one-way function supplies its own hard function.** -/
theorem SuperHalfExponential.parameters (h : SuperHalfExponential s) (hs : SizeBound s)
    (owf : OneWayFunctionExists (UpToLoss s)) (b : ℕ) : Nonempty (Parameters (UpToLoss s) b) := by
  have := h.isStandard hs
  obtain ⟨G, hG, c, hc, secure⟩ := owf.generatorExists.stretch (m := (· + 1)) (by efficient)
  have hcb := mul_ne_zero hc b.succ_ne_zero
  -- With `λ = s_{c (b + 1)}(k)`, circuits of size `λ ^ b` are too small to attack the miniature.
  have lengths : ∀ᶠ k in atTop, b ≤ afterLoss s (c * (b + 1)) k ∧ (k + 1) ^ 2 ≤ afterLoss s (c * (b + 1)) k := by
    filter_upwards [h.pow_le_afterLoss hs.monotone hcb (u := 2 * 2) (by decide), eventually_ge_atTop (b + 2)] with k le large
    have square : (k + 1) ^ 2 ≤ k ^ (2 * 2) := pow_mul k 2 2 ▸ Nat.pow_le_pow_left (by nlinarith) 2
    exact ⟨le_trans (by omega) ((Nat.le_self_pow (by decide) k).trans le), square.trans le⟩
  have hard : ∀ᶠ k in atTop, ¬HasCirc (bruteForce (G k)) (afterLoss s (c * (b + 1)) k ^ b) := by
    filter_upwards [secure, lengths, h.le_afterLoss hs.monotone hc, eventually_ge_atTop 3]
      with k secure lengths le large circuit
    refine bruteForce_hard secure ((one_div_natCast_le three_pos (large.trans le)).trans_lt (by norm_num)) (circuit.mono ?_)
    exact (Nat.pow_le_pow_right (lengths.2.trans_lt' (Nat.pow_pos k.succ_pos)) b.le_succ).trans
      (afterLoss_pow_le hs.monotone hc b.succ_ne_zero (Nat.le_self_pow b.succ_ne_zero k))
  have short : ∀ᶠ n in atTop, afterLoss s (c * (b + 1)) (miniature n) ≤ n := by
    filter_upwards [tendsto_miniature.eventually (hs.afterLoss_le hcb), eventually_gt_atTop 0] with n le pos
    exact le.trans (Nat.pow_le_of_le_log pos.ne' (Nat.sqrt_le_self _))
  -- The honest parties try all the keys of the miniature.
  have hk : PTime enc miniature := by unfold miniature; ptime
  have keys : Listed enc fun n => Str (miniature n) := .cube hk <|
    (pbound_of_polyBounded polyBounded_miniature).two_pow_of_le fun n => Nat.le_of_succ_le (Nat.le_self_pow two_ne_zero _)
  obtain ⟨p, -⟩ := Parameters.of_eventually (L := UpToLoss s) (κ := fun n => afterLoss s (c * (b + 1)) (miniature n))
    (h := fun n => bruteForce (G (miniature n)))
    (hard := tendsto_miniature.eventually hard)
    (secure := h.short_keys_secure hs.monotone hcb)
    (ptime_keyLength := (hs.btime_afterLoss _ hk).ptime (pbound_of_polyBounded (PolyBounded.id.of_eventually_le short)))
    (ptime_inputLength := by ptime)
    (efficient := by unfold bruteForce; efficient [hG.call])
    (affordable := polyBounded_miniature.mono fun n => Nat.pow_le_pow_right two_pos (Nat.div_le_self ..))
    (lengths := ((tendsto_miniature.eventually lengths).and short).mono fun _ => and_assoc.1)
  exact ⟨p⟩

end PerfectCorrectness
