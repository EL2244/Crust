import Homomorphic.Efficiency.Algorithms
import Homomorphic.Efficiency.Voter
import Homomorphic.Parameters.Estimates
import Homomorphic.Voting.Correctness
import Homomorphic.Voting.Security

/-!
# Putting the scheme together

The unreliable gate from sparse LPN goes into von Neumann's construction, and the result is written on bit strings. It is correct
up to a size that is limited by `2 ^ M` and by `2 ^ n`, and secure up to a size that is also limited by the hardness of sparse LPN.
-/

set_option synthInstance.maxSize 4096

noncomputable section
namespace Homomorphic
open Complexity Cryptography Filter Real Shared

theorem LeveledScheme.monotonic_correct (E : LeveledScheme) : Monotonic E.Correct := fun _ _ _ _ _ correct size error d depth =>
  let ⟨fresh, evaluated⟩ := correct d (depth.trans size)
  ⟨fun x => (fresh x).trans error, fun m C shallow small x => (evaluated m C shallow (small.trans size) x).trans error⟩

theorem LeveledScheme.monotonic_secure (E : LeveledScheme) : Monotonic E.Secure := fun _ _ _ _ _ secure size error d depth x x' =>
  (secure d (depth.trans size) x x').mono size error

namespace Tuning
variable (T : Tuning)

/-- The unreliable gate for the security parameter `n`, which is rounded up to a power of two. -/
abbrev gate (n : ℕ) := sparseGate (T.stage (Nat.clog 2 n)) (T.I (Nat.clog 2 n))

/-- The shape of the keys and the copies between gates. -/
abbrev base (n : ℕ) : Shape := T.stage (Nat.clog 2 n) (T.I (Nat.clog 2 n))

abbrev SecretKey (n : ℕ) : Type := (Fin (T.M (Nat.clog 2 n)) → Key (T.base n)) × (Fin (T.M (Nat.clog 2 n)) → Key (T.base n))

abbrev Ciphertext (n : ℕ) : Type := F2 × (Fin (T.M (Nat.clog 2 n)) → Light (T.base n))

/-- Construction 8.3 on bit strings, with a circuit `W` of `O(R)` gates. -/
structure Construction where
  c : ℕ
  w : ℕ → ℕ
  W : ∀ n, Gates (Ballot (T.M (Nat.clog 2 n))) Unit (w n)
  linear : ∀ n, w n ≤ c * (T.M (Nat.clog 2 n) + 1)
  voter : ∀ n, IsVoter (W n)
  E : LeveledScheme
  implements : E.Implements (SK := T.SecretKey) (Ct := T.Ciphertext) fun a => (T.gate a.1).leveled (W a.1) a.2

/-- The four algorithms take polynomial time. -/
theorem exists_construction : Nonempty T.Construction := by
  obtain ⟨c, w, W, hW, spec⟩ := exists_voter T.M_time
  have first : PTime enc fun a : ℕ × ℕ => a.1 := PTime.self.fst
  have time := (sparseGate_isEfficient (D := fun a : ℕ × ℕ => T.stage (Nat.clog 2 a.1)) (T.ptime_stage first)
    (T.ptime_I first)).leveled (T.M_time.pull _ first) (hW.pull _ first) PTime.self.snd
  have base : PTime enc T.base :=
    PTime.subst (f := fun n => T.stage (Nat.clog 2 n)) (T.ptime_stage PTime.self) (T.ptime_I PTime.self)
  have keys := (legible_key base).tuples T.M_time
  have sender := (legible_table base (.fin (ptime_L base))).tuples T.M_time
  have level := ((legible_gateTables (D := fun n => T.stage (Nat.clog 2 n)) (T.ptime_stage PTime.self)
    (T.ptime_I PTime.self)).tuples hW.size).tuples T.M_time
  have publicKey := (sender.pull _ first).prod ((level.pull _ first).tuples PTime.self.snd)
  obtain ⟨E, implements⟩ := time.exists_implements (SK := T.SecretKey) (Ct := T.Ciphertext) (fun _ _ => rfl) publicKey
    (keys.prod keys) (Legible.bit.prod ((legible_light base).tuples T.M_time))
  exact ⟨c, w, W, fun n => (spec n).1, fun n => (spec n).2, E, implements⟩

/-- All parameters are polynomial in `n`. -/
theorem exists_bound (c : ℕ) : ∃ B, PolyBounded B ∧ ∀ n S, 2 ≤ n → n ≤ S → T.I (Nat.clog 2 n) ≤ B S ∧ T.M (Nat.clog 2 n) ≤ B S ∧
    c * (T.M (Nat.clog 2 n) + 1) ≤ B S ∧ ∀ i ≤ T.I (Nat.clog 2 n), codeLength (T.stage (Nat.clog 2 n) i) ≤ B S := by
  have := T.M_time; have := T.ptime_I PTime.self; have := (T.ptime_stage PTime.self).codeLength
  have total : PTime enc fun n => T.I (Nat.clog 2 n) + T.M (Nat.clog 2 n) + c * (T.M (Nat.clog 2 n) + 1) +
      (Finset.range (T.I (Nat.clog 2 n) + 1)).sup fun i => codeLength (T.stage (Nat.clog 2 n) i) := by ptime
  obtain ⟨a, bound⟩ := (polyBounded_of_pbound total.pbound).exists_le_pow
  refine ⟨(· ^ a), by fun_prop, fun n S two le => ?_⟩
  have := (bound n two).trans (Nat.pow_le_pow_left le a)
  dsimp only
  exact ⟨by omega, by omega, by omega, fun i hi =>
    (Finset.le_sup (f := fun i => codeLength (T.stage (Nat.clog 2 n) i))
      (Finset.mem_range.2 (Nat.lt_add_one_of_le hi))).trans (by omega)⟩

/-- Sparse LPN is hard for circuits of size `S` in the dimensions from `n` to `n³`. -/
def HardNear (n S : ℕ) (σ : ℝ) : Prop :=
  ∀ ρ, n ≤ 2 ^ ρ → 2 ^ ρ ≤ n ^ 3 → HardToRecover T.k (2 ^ ρ) (2 * rowCount T.k T.μ (2 ^ ρ)) (T.noise ρ) S σ

/-- These dimensions include those of all stages, and the tables have at least as much noise as the assumption. -/
theorem hard_stages : ∀ᶠ n in atTop, ∀ {S S' : ℕ} {σ : ℝ} (i : ℕ), let D := T.stage (Nat.clog 2 n) i
    T.HardNear n S σ → S' + 2 * D.m ≤ S → HardToRecover D.k D.n (2 * D.m) D.η S' σ := by
  obtain ⟨r₀, rate⟩ := eventually_atTop.1 T.rate
  filter_upwards [eventually_clog (T.few_stages.and (eventually_ge_atTop r₀)), eventually_gt_atTop 0]
    with n ⟨few, late⟩ pos S S' σ i
  intro D hard size
  obtain ⟨nonneg, lower, upper, quiet⟩ := rate (Nat.clog 2 n + (T.I (Nat.clog 2 n) - i)) (by omega) (Nat.clog 2 n)
  refine (hard _ ((Nat.le_pow_clog one_lt_two n).trans (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _))) ?_).more_noise
    nonneg lower (upper.trans (by linarith)) size
  refine Nat.le_of_mul_le_mul_right (c := 2 ^ 3) ?_ (by norm_num)
  calc _ ≤ (2 ^ Nat.clog 2 n) ^ 3 := by rw [← pow_add, ← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega)
    _ ≤ _ := (Nat.pow_le_pow_left (Nat.pow_clog_lt_mul one_lt_two pos).le 3).trans_eq (by ring)

variable {T}

/-- **Proposition 8.4.** The scheme is correct up to the size `S`, if both `M` and `n` are at least `8 log S`. -/
theorem Construction.correct (C : T.Construction) : ∀ᶠ n in atTop, ∀ S ≥ n,
    S ^ 8 ≤ 2 ^ T.M (Nat.clog 2 n) → S ^ 8 ≤ 2 ^ n → C.E.Correct n S (1 / S) := by
  filter_upwards [eventually_clog ((T.errs C.c).and T.M_pos), eventually_ge_atTop 3]
    with n ⟨⟨δ, errs, reliable⟩, pos⟩ three S large blocks coins d depth
  have three : (3 : ℝ) ≤ S := by exact_mod_cast three.trans large
  have vote : (3 / 5 : ℝ) ^ T.M (Nat.clog 2 n) ≤ 1 / S ^ 4 := by
    simpa only [Nat.cast_pow] using
      pow_le_one_div (ρ := 3 / 5) (j := 2) (X := S ^ 4) (by norm_num) (by norm_num) (Nat.pow_pos (by omega)) (by rwa [← pow_mul])
  have rounding : (1 : ℝ) / 2 ^ n ≤ 1 / S ^ 4 :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (Nat.pow_le_pow_right (by omega) (by omega)).trans coins)
  have total : (d + 1) * (S + 2) * (3 / 5 : ℝ) ^ T.M (Nat.clog 2 n) + 1 / 2 ^ n ≤ 1 / S :=
    calc _ ≤ (S + 1) * (S + 2) * (1 / S ^ 4) + (1 / S ^ 4 : ℝ) := by gcongr (?_ + 1) * _ * ?_ + ?_; exact_mod_cast depth
      _ ≤ _ := by field_simp; nlinarith [sq_nonneg (S : ℝ)]
  refine ⟨fun x => (C.implements.correct errs.correct x).trans (le_trans ?_ total), fun m P shallow small x =>
    (C.implements.evaluates (errs.evaluates (C.voter n) pos (reliable _ (C.linear n)) S) m P shallow small x).trans total⟩
  exact add_le_add (le_mul_of_one_le_left (by positivity) (by nlinarith [d.cast_nonneg (α := ℝ)])) le_rfl

/-- **Inequality (9.1).** Let `1 / X` bound both `2 ^ (-n)` and the correlation that the XOR lemma leaves after `M` blocks, and let
sparse LPN be hard for a size polynomial in `X`. Then the advantage is at most a polynomial in `S`, divided by `X`. -/
theorem Construction.advantage_le (C : T.Construction) {σ : ℝ} (nonneg : 0 ≤ σ) (lt : σ < 1) :
    ∃ p loss, PolyBounded p ∧ PolyBounded loss ∧ ∀ᶠ n in atTop, ∀ S X : ℕ, n ≤ S → loss S ≤ X →
      (1 - 2 * ((1 - σ) / 5)) ^ T.M (Nat.clog 2 n) ≤ 1 / X → X ≤ 2 ^ n → T.HardNear n (p X) σ → C.E.Secure n S (loss S / X) := by
  obtain ⟨p, _, gate_hides⟩ := sparseGate_hides
  obtain ⟨B, _, bound⟩ := T.exists_bound C.c
  let advantage (S : ℕ) := (2 * S * B S + 1) * B S * ((B S + 2) * (B S * 2) + 1) + 2
  refine ⟨fun X => p X + 2 * X, fun S => S + B S + advantage S, by fun_prop, by fun_prop, ?_⟩
  filter_upwards [eventually_clog (T.valid.and <| (T.enoughVotes lt).and T.shortMessages), T.hard_stages, eventually_ge_atTop 2]
    with n ⟨valid, votes, short⟩ stages two S X large room xor coins hard d depth x x'
  obtain ⟨hI, hM, hw, shapes⟩ := bound n S two large
  have rounding : (1 : ℝ) / 2 ^ n ≤ 1 / X := by exact_mod_cast one_div_natCast_le (by omega) coins
  have hides := gate_hides (S := X) (B := B S) nonneg (by omega) short (fun i le => ⟨valid i, votes i, shapes i le, xor⟩)
    fun i le => stages i hard (by have := le_codeLength (T.stage (Nat.clog 2 n) i); have := shapes i le; omega)
  refine (C.implements.hides (hides.leveled (C.W n) d) x x').mono (by omega) ?_
  have := (C.linear n).trans hw
  generalize (1 : ℝ) / 2 ^ n = ε at rounding
  calc _ ≤ 1 / X + (2 * S * B S + 1) * B S * ((B S + 2) * (B S * (1 / X + 1 / X)) + 1 / X) + (1 / X : ℝ) := by gcongr
    _ = advantage S / X := by push_cast [advantage]; ring
    _ ≤ _ := by gcongr; exact Nat.le_add_left _ _

/-- **The reduction.** The scheme is secure up to the size `S`, if sparse LPN is hard for the size `S ^ c` and both `M` and `n` are
at least `c log S`. -/
theorem Construction.secure (C : T.Construction) {σ : ℝ} (lt : σ < 1) : ∃ c : ℕ, ∀ᶠ n in atTop, ∀ S ≥ n,
    S ^ c ≤ 2 ^ T.M (Nat.clog 2 n) → S ^ c ≤ 2 ^ n → T.HardNear n (S ^ c) σ → C.E.Secure n S (1 / S) := by
  have nonneg := le_max_left 0 σ
  have below := max_lt one_pos lt
  obtain ⟨p, loss, poly, _, advantage⟩ := C.advantage_le nonneg below
  obtain ⟨j, half⟩ := exists_pow_lt_of_lt_one one_half_pos (show 1 - 2 * ((1 - max 0 σ) / 5) < 1 by linarith)
  let X (S : ℕ) := (loss S + 1) * S
  have hX : PolyBounded X := by fun_prop
  obtain ⟨c, size⟩ := ((poly.comp hX).add (hX.add (hX.pow j))).exists_le_pow
  refine ⟨c, ?_⟩
  filter_upwards [advantage, eventually_ge_atTop 2] with n advantage two S large blocks coins hard
  have := size S (by omega)
  have pos : 0 < X S := Nat.mul_pos (Nat.succ_pos _) (by omega)
  refine C.E.monotonic_secure (advantage S (X S) large ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by omega)))
    (pow_le_one_div (by linarith) half.le pos (by omega)) (by omega)
    fun r low high A circ => (hard r low high A (circ.mono (by omega))).trans (le_max_right _ _)) le_rfl ?_
  rw [div_le_div_iff₀ (Nat.cast_pos.2 pos) (Nat.cast_pos.2 (by omega)), one_mul]
  exact_mod_cast Nat.mul_le_mul_right S (Nat.le_succ (loss S))

end Tuning
end Homomorphic
