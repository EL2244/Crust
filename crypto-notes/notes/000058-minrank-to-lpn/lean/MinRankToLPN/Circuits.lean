import MinRankToLPN.Circuits.Costs
import PlainMinRank.Attackers.Primitives
import Shared.Cryptography.Asymptotics
import Shared.LinearAlgebra.GrowthTactic

/-!
# The regimes of real circuits

We give "for large `q`, and with negligible advantage" its meaning. Support learning is assumed to have hardness `S⁴`, times a large
enough power of `q`. The reduction takes two square roots of the advantage, so its claims hold with the advantage `1 / S⁴` at first,
then with `1 / S²`, and with `1 / S` at the end. The unit `q` is a power of two near a small power of the number of unknowns.
-/

noncomputable section
namespace MinRankToLPN
open Complexity Cryptography PlainMinRank Filter

/-- The standing assumptions of Section 8.2, with the constant `c`. -/
structure Standing (𝒞 : Circuits) (c q S : ℕ) : Prop where
  large : c ≤ q
  power_of_two : ∃ n, q = 2 ^ n
  size_pos : 0 < S
  rare : q ^ c * S ^ 4 ≤ 2 ^ q
  hard : ∀ m b K r v : ℕ, m ≤ q ^ c → b ≤ q ^ c → K ≤ q ^ c → v ≤ q ^ c → q ≤ r → 2 * r ≤ m →
    q * m * v ≤ K * r → q * m * b ≤ K * r ^ 2 → 𝒞.LooksUniform (supportLearning m b K r v) (q ^ c * S ^ 4) (1 / (q ^ c * S ^ 4 : ℕ))

/-- The claims that follow from the standing assumptions, against attackers of size `S · poly(q)` and with the advantage
`1 / (Sᵖ · poly(q))`. -/
def regime (𝒞 : Circuits) (p : ℕ) : Filter Scale where
  sets := {P | ∀ d, ∀ᶠ c in atTop, ∀ (s : Scale) S,
    Standing 𝒞 c s.q S → Costs 𝒞 s.tests s.q S d → 1 / (s.q ^ d * S ^ p : ℕ) ≤ s.ε → s ∈ P}
  univ_sets _ := .of_forall fun _ _ _ _ _ _ => trivial
  sets_of_superset h sub d := (h d).mono fun _ h s S a b c => sub (h s S a b c)
  inter_sets h h' d := ((h d).and (h' d)).mono fun _ h s S a b c => ⟨h.1 s S a b c, h.2 s S a b c⟩

variable {𝒞 : Circuits} {a c q S d d' p p' : ℕ}

theorem Standing.pos (h : Standing 𝒞 c q S) : 0 < q := h.power_of_two.elim fun n e => e ▸ Nat.two_pow_pos n

theorem Standing.inv_le (h : Standing 𝒞 c q S) (hd : d ≤ d') (hp : p ≤ p') :
    (1 / (q ^ d' * S ^ p' : ℕ) : ℝ) ≤ 1 / (q ^ d * S ^ p : ℕ) :=
  one_div_natCast_le (Nat.mul_pos (Nat.pow_pos h.pos) (Nat.pow_pos h.size_pos))
    (Nat.mul_le_mul (Nat.pow_le_pow_right h.pos hd) (Nat.pow_le_pow_right h.size_pos hp))

theorem isRegime (𝒞 : Circuits) (hp : p ≤ 4) : Regime (regime 𝒞 p) where
  large n _ := (eventually_ge_atTop n).mono fun _ le _ _ h _ _ => le.trans h.large
  power_of_two _ := .of_forall fun _ _ _ h _ _ => h.power_of_two
  small d := (eventually_ge_atTop d).mono fun c le s S h _ hε => by
    have rare := one_div_natCast_le (Nat.mul_pos (Nat.pow_pos h.pos) (Nat.pow_pos h.size_pos)) h.rare
    rw [Nat.cast_pow, Nat.cast_ofNat] at rare
    exact rare.trans ((h.inv_le le hp).trans hε)
  absorb_one {P} claim d := (claim (d + 1)).mono fun c claim s S h costs hε => by
    have pos : (0 : ℝ) < s.q := Nat.cast_pos.2 h.pos
    have : P ⟨s.tests, s.q, s.q * (s.ε / s.q)⟩ := claim ⟨s.tests, s.q, s.ε / s.q⟩ S h (costs.mono h.pos d.le_succ) <| by
      rw [pow_succ, mul_right_comm, Nat.cast_mul, ← div_div]
      exact div_le_div_of_nonneg_right hε pos.le
    rwa [mul_div_cancel₀ _ pos.ne'] at this

instance : Robust (regime 𝒞 p) where
  afterDegree e _ claim d := (claim ((e + 1) * d)).mono fun _ claim s S h costs hε =>
    claim ⟨_, s.q, _⟩ S h (costs.afterDegree e) ((h.inv_le (Nat.le_mul_of_pos_left d e.succ_pos) le_rfl).trans hε)

theorem squareRoot (𝒞 : Circuits) (p : ℕ) : SquareRoot (regime 𝒞 (p * 2)) (regime 𝒞 p) where
  once claim d := (claim d).mono fun _ claim s S h costs hε => claim s S h costs ((h.inv_le le_rfl (by omega)).trans hε)
  twice claim d := by
    filter_upwards [claim (d * 2 + 1), eventually_ge_atTop 10] with c claim large s S h costs hε
    refine claim ⟨_, s.q, _⟩ S h ((costs.twice h.size_pos (large.trans h.large)).mono h.pos (by omega))
      ((h.inv_le (Nat.le_succ _) le_rfl).trans ?_)
    rw [pow_mul, pow_mul, ← mul_pow, Nat.cast_pow, ← one_div_pow]
    exact pow_le_pow_left₀ (by positivity) hε 2

theorem supportLearningIsHard (𝒞 : Circuits) : SupportLearningIsHard (regime 𝒞 4) := fun F d => by
  filter_upwards [eventually_ge_atTop F, eventually_ge_atTop d, eventually_ge_atTop 4, eventually_ge_atTop ((3 * F + 2) * d)]
    with c hF hd four enough s S h costs hε m b K r v hm hb hK hv hr half many wide
  have range : s.q ^ F ≤ s.q ^ c := Nat.pow_le_pow_right h.pos hF
  refine (costs.near (h.hard m b K r v (hm.trans range) (hb.trans range) (hK.trans range) (hv.trans range) hr half many wide)
    ?_).mono ((h.inv_le hd le_rfl).trans hε)
  rw [mul_comm S]
  refine Nat.mul_le_mul (le_trans ?_ (Nat.pow_le_pow_right h.pos enough)) (Nat.le_self_pow (by omega) S)
  have size {n} (hn : n ≤ s.q ^ F) : n * (m * b) ≤ s.q ^ (3 * F) := (Nat.mul_le_mul hn (Nat.mul_le_mul hm hb)).trans_eq (by ring)
  rw [pow_mul, pow_succ']
  refine Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (le_trans ?_ (Nat.mul_le_mul_left (s.q ^ (3 * F)) (four.trans h.large)))) d
  simp only [len_prod, len_fun, len_matrix, len_F2, Fintype.card_fin, mul_one]
  linarith [size hK, size hv, Nat.one_le_pow (3 * F) s.q h.pos]

/-! ## The choice of the unit -/

/-- A power of two near the `a`-th root of `k`. -/
def root (a k : ℕ) : ℕ := 2 ^ (Nat.log 2 k / a)

theorem root_bounds (pos : 0 < a) : ∀ᶠ k : ℕ in atTop, root a k ^ a ≤ k ∧ k ≤ root a k ^ (2 * a) := by
  filter_upwards [eventually_ge_atTop (2 ^ a), eventually_gt_atTop 0] with k large hk
  simp only [root, ← pow_mul]
  refine ⟨(Nat.pow_le_pow_right two_pos (Nat.div_mul_le_self _ _)).trans (Nat.pow_log_le_self _ hk.ne'),
    (Nat.lt_pow_succ_log_self one_lt_two k).le.trans (Nat.pow_le_pow_right two_pos ?_)⟩
  rw [Nat.succ_eq_add_one]
  nlinarith [Nat.div_pos (Nat.le_log_of_pow_le one_lt_two large) pos, Nat.lt_mul_div_succ (Nat.log 2 k) pos]

/-- If `log S` is a small enough power of `k`, then a probability that is exponentially small in the root is negligible. -/
theorem root_rare (c : ℕ) (pos : 0 < a) :
    ∀ᶠ k : ℕ in atTop, ∀ S, Nat.log 2 S ^ (2 * (2 * a)) ≤ k → c ≤ root a k ∧ k ^ c * S ^ 4 ≤ 2 ^ root a k := by
  filter_upwards [root_bounds pos, eventually_ge_atTop (2 ^ (c + 5)),
    show ∀ᶠ k : ℕ in atTop, Nat.log 2 k ^ (2 * (2 * a)) ≤ k by growth] with k ⟨_, above⟩ large slow S rare
  obtain ⟨T, hk, hS, rare⟩ : ∃ T, k ≤ T ∧ S ≤ T ∧ Nat.log 2 T ^ (2 * (2 * a)) ≤ k :=
    (le_total k S).elim (fun le => ⟨S, le, le_rfl, rare⟩) fun le => ⟨k, le_rfl, le, slow⟩
  have log : Nat.log 2 T ^ 2 ≤ root a k :=
    (Nat.pow_le_pow_iff_left (n := 2 * a) (by omega)).1 ((pow_mul _ 2 (2 * a)).ge.trans (rare.trans above))
  have log' : c + 5 ≤ Nat.log 2 T := Nat.le_log_of_pow_le one_lt_two (large.trans hk)
  have exponent : (Nat.log 2 T + 1) * (c + 4) ≤ root a k := by linarith [Nat.mul_le_mul_left (Nat.log 2 T) log']
  refine ⟨by linarith [Nat.zero_le (Nat.log 2 T * (c + 4))], ?_⟩
  calc k ^ c * S ^ 4 ≤ T ^ (c + 4) := by rw [pow_add]; gcongr
    _ ≤ (2 ^ (Nat.log 2 T + 1)) ^ (c + 4) := Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two T).le _
    _ ≤ _ := (pow_mul ..).ge.trans (Nat.pow_le_pow_right two_pos exponent)

/-- The conclusion of Theorem 7.4 gives the standing assumptions. -/
theorem exists_standing (𝒞 : Circuits) (c : ℕ) (pos : 0 < a) : ∃ e > 0, ∃ C, ∀ᶠ k : ℕ in atTop, ∀ S > 0,
    Nat.log 2 S ^ C ≤ k → 𝒞.AllShapesAreHard c e k (k ^ c * S ^ 4) (1 / (k ^ c * S ^ 4 : ℕ)) →
      ∃ q, Standing 𝒞 c q S ∧ q ^ a ≤ k ∧ k ≤ q ^ (2 * a) := by
  refine ⟨((2 * a : ℕ) : ℝ)⁻¹, by positivity, 2 * (2 * a), ?_⟩
  filter_upwards [root_bounds pos, root_rare c pos] with k ⟨below, above⟩ h S hS rare shapes
  have range : root a k ^ c ≤ k ^ c := Nat.pow_le_pow_left ((Nat.le_self_pow pos.ne' _).trans below) c
  have size := Nat.mul_le_mul_right (S ^ 4) range
  replace shapes := 𝒞.monotonic_allShapesAreHard c _ shapes size
    (one_div_natCast_le (Nat.mul_pos (Nat.pow_pos (a := root a k) (Nat.two_pow_pos _)) (Nat.pow_pos hS)) size)
  refine ⟨root a k, ⟨(h S rare).1, ⟨_, rfl⟩, hS, size.trans (h S rare).2, ?_⟩, below, above⟩
  intro m b K r v hm hb hK hv hr half many wide
  have margin : (k : ℝ) ^ ((2 * a : ℕ) : ℝ)⁻¹ ≤ root a k :=
    (Real.rpow_le_rpow k.cast_nonneg (by exact_mod_cast above) (by positivity)).trans
      (Real.pow_rpow_inv_natCast (n := 2 * a) (root a k).cast_nonneg (by omega)).le
  have rpos : (0 : ℝ) < r := Nat.cast_pos.2 ((Nat.two_pow_pos _).trans_le hr)
  refine shapes.support m b K r v (hm.trans range) (hb.trans range) (hK.trans range) (hv.trans range)
    (margin.trans (Nat.cast_le.2 hr)) half (le_trans (b := root a k * m * max (v : ℝ) (b / r)) (by gcongr) ?_)
  rcases le_total (v : ℝ) (b / r) with le | le
  · rw [max_eq_right le, ← mul_div_assoc, div_le_iff₀ rpos, mul_assoc (K : ℝ), ← pow_two]
    exact_mod_cast wide
  · rw [max_eq_left le]
    exact_mod_cast many

end MinRankToLPN
