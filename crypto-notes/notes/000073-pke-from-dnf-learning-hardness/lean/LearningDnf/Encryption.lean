import LearningDnf.Encryption.Exponents
import LearningDnf.Encryption.Pads
import LearningDnf.Encryption.Shallow
import LearningDnf.Identity

/-! # Encryption from a lookup generator (Section 10.3)

The scheme is that of Three XORs. It computes with tables of 2^n bits, in time 2^O(n), and it never sees the generator.
It is secure if the hint problem is hard and two further conditions hold at a level n^δ with δ > 1. A generator of order
b gives both at about the level b^γ, and it fits into the scheme as long as b is at most n^θ for some θ < 1. So we take
θ close to 1. -/

noncomputable section
namespace LearningDnf
open Filter Generic Encryption
open Pke (UpExp LowExp upExp_floor_rpow lowExp_floor_rpow)

variable {β γ δ θ : ℝ} {q : ℕ}

/-- **(Growing shallow).** A generator of order b = n^θ has size 2^O(b) and depth O(log b). -/
theorem growing_shallow (generators : LookupGenerators γ) (θ_pos : 0 < θ) (one_lt : 1 < δ) (δ_lt : δ < γ * θ) (q : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ D, D ^ q ≤ n ∧ ∀ L ≤ ⌊(n : ℝ) ^ δ⌋₊, ShallowWeakPrf n (4 * ⌊(n : ℝ) ^ θ⌋₊) D L := by
  have γ_pos : 0 < γ := by by_contra h; nlinarith
  have order := (lowExp_floor_rpow θ_pos.le).tendsto θ_pos
  have security := (lowExp_floor_rpow γ_pos.le).comp (lowExp_floor_rpow θ_pos.le) γ_pos θ_pos
  filter_upwards [order.eventually generators, order.eventually (eventually_ge_atTop 5),
    ((UpExp.id.const_mul 4).add_const zero_le_one 3).eventually_le security (one_lt.trans δ_lt),
    (upExp_floor_rpow (zero_le_one.trans one_lt.le)).eventually_le security δ_lt,
    ((upExp_floor_rpow θ_pos.le).clog.add_const le_rfl 4).eventually_pow_le (a := 1) (b := q) (by simp)]
    with n generator long addresses level depth
  refine ⟨_, depth.trans_eq (pow_one n), fun L le => ?_⟩
  exact shallow_of_generator (generator.mono (by omega) le_rfl le_rfl le_rfl (le.trans level)) addresses long (by omega)
    Nat.lt_two_pow_self.le (Nat.le_pow_clog one_lt_two _) le_rfl le_rfl

/-- **(Growing pads).** The overhead of the identity is n^o(1), so every setting with ω ≥ n^(1/q) has room for it. -/
theorem growing_pads {κ c₀ : ℕ} (large : Large κ c₀) (hints : Hint γ) (generators : LookupGenerators γ) (θ_pos : 0 < θ)
    (one_lt : 1 < δ) (δ_lt : δ < γ * θ) (q_pos : 0 < q) :
    ∀ᶠ n : ℕ in atTop, ∀ W j z, Setting c₀ W j → U κ j * z = n → n ≤ (2 ^ j) ^ q → ⌊(n : ℝ) ^ θ⌋₊ ≤ z →
      ∀ L ≤ ⌊(n : ℝ) ^ δ⌋₊, PadsAt κ j z L := by
  have γ_pos : 0 < γ := by by_contra h; nlinarith
  have monotone {a b : ℕ} (le : a ≤ b) : ⌊(a : ℝ) ^ γ⌋₊ ≤ ⌊(b : ℝ) ^ γ⌋₊ :=
    Nat.floor_le_floor (Real.rpow_le_rpow (Nat.cast_nonneg a) (Nat.cast_le.2 le) γ_pos.le)
  obtain ⟨c, c_pos, pads⟩ := pads_of_generator
  -- The overhead is τ = n^(η/c), with η below 1/q and δ - 1.
  have q_pos' : (0 : ℝ) < q := Nat.cast_pos.2 q_pos
  have c_pos' : (0 : ℝ) < c := Nat.cast_pos.2 c_pos
  obtain ⟨η, η_pos, small⟩ := exists_between (lt_min (one_div_pos.2 q_pos') (sub_pos.2 one_lt))
  rw [lt_min_iff, lt_div_iff₀ q_pos'] at small
  have overhead : UpExp (fun n => ⌊(n : ℝ) ^ (η / c)⌋₊ ^ c) η :=
    ((upExp_floor_rpow (div_pos η_pos c_pos').le).pow c).mono (le_of_eq (by field_simp))
  have order := lowExp_floor_rpow θ_pos.le
  obtain ⟨z₀, at_large⟩ := eventually_atTop.1 <| (Filter.Eventually.and generators hints).and <|
    (eventually_gt_atTop 0).and (UpExp.id.mul UpExp.id |>.eventually_le_two_pow LowExp.id one_pos)
  filter_upwards [identities_for_many_lookups (div_pos η_pos c_pos'),
    (order.tendsto θ_pos).eventually (eventually_ge_atTop z₀),
    overhead.eventually_pow_le (a := 1) (b := q) (by simpa using small.1), UpExp.id.eventually_le_two_pow order θ_pos,
    ((upExp_floor_rpow (zero_le_one.trans one_lt.le)).add ((overhead.mul UpExp.id).mono (by linarith [small.2]))).eventually_le
      ((lowExp_floor_rpow γ_pos.le).comp order γ_pos θ_pos) δ_lt]
    with n identities long room n_le level W j z setting hn ω_ge z_ge L le
  obtain ⟨⟨generator, -⟩, z_pos, key_fits⟩ := at_large z (by omega)
  have hint := (at_large (2 * z) (by omega)).1.2
  have level := level.trans (monotone z_ge)
  have level' := level.trans (monotone (show z ≤ 2 * z by omega))
  have z_le : z ≤ n := hn ▸ Nat.le_mul_of_pos_left z (Nat.pow_pos j.two_pow_pos)
  exact pads large setting hn z_pos z_pos key_fits (n_le.trans (Nat.pow_le_pow_right two_pos z_ge)) (identities z z_pos z_le)
    ((Nat.pow_le_pow_iff_left q_pos.ne').1 (room.trans ((pow_one n).trans_le ω_ge)))
    (generator.mono z_pos (by omega) le_rfl le_rfl (by omega)) (hintIsHard_of_le hint (by omega))

/-- **Theorem 7.5.** A hard hint problem and lookup generators, both at the exponent γ > 1, give encryption at every
smaller exponent. -/
theorem encryption_of_generators (one_lt : 1 < γ) (hints : Hint γ) (generators : LookupGenerators γ) (β_lt : β < γ) :
    ThreeXors.EncryptionExists fun _ t => ⌈(2 : ℝ) ^ Real.logb 2 t ^ β⌉₊ := by
  -- Choose max(1, β) < δ < γ θ with θ < 1, and fractions θ < a/d < 1 and max(1, β) < b/d < (b + 1)/d ≤ δ.
  have γ_pos : 0 < γ := by linarith
  obtain ⟨δ, above, δ_lt_γ⟩ := exists_between (max_lt one_lt β_lt)
  have one_lt_δ := (max_lt_iff.1 above).1
  obtain ⟨θ, δ_lt, θ_lt⟩ := exists_between ((div_lt_one γ_pos).2 δ_lt_γ)
  have θ_pos : 0 < θ := (div_pos (by linarith) γ_pos).trans δ_lt
  rw [div_lt_iff₀' γ_pos] at δ_lt
  obtain ⟨a, b, d, a_lt, θ_lt, β_lt, le_δ⟩ := exists_fractions (zero_le_one.trans (le_max_left 1 β)) above θ_lt
  have d_pos : 0 < d := by omega
  have d_lt : d < b := by exact_mod_cast (le_mul_of_one_le_left (Nat.cast_nonneg d) (le_max_left 1 β)).trans_lt β_lt
  -- The Three XORs scheme for these fractions.
  obtain ⟨κ, c₀, large, -, -, schemes⟩ := ThreeXors.pads_give_public_keys
  obtain ⟨scheme, key, enc, dec, secure⟩ := schemes a b (b + 1) (b + 1) d a_lt (by omega) (by omega) (by omega) (by omega)
  have hint_condition : ∃ N, ∀ y ≥ N, ∀ L, L ^ d ≤ y ^ (b + 1) → HintIsHard y L := eventually_atTop.1 <| by
    filter_upwards [hints, eventually_gt_atTop 0] with y hard pos L le
    exact hintIsHard_of_le hard (le_floor_of_pow_le le d_pos pos (le_δ.trans (by gcongr)))
  obtain ⟨t₀, secure⟩ := secure hint_condition fun q q_pos => eventually_atTop.1 <| by
    filter_upwards [growing_pads large hints generators θ_pos one_lt_δ δ_lt q_pos,
      growing_shallow generators θ_pos one_lt_δ δ_lt q,
      ((upExp_floor_rpow θ_pos.le).const_mul 4).eventually_pow_le θ_lt, eventually_gt_atTop 0]
      with n pads shallow fits pos L le
    obtain ⟨D, depth, shallow⟩ := shallow
    replace le := le_floor_of_pow_le le d_pos pos le_δ
    refine ⟨fun W j z setting _ hn ω_ge z_ge => pads W j z setting hn ω_ge ?_ _ (by omega), _, D, fits, depth, shallow L le⟩
    have := (Nat.pow_le_pow_iff_left d_pos.ne').1 (fits.trans z_ge)
    omega
  refine ⟨scheme, key, enc, dec, fun _ => eventually_atTop.1 ?_⟩
  filter_upwards [eventually_level β_lt, eventually_ge_atTop t₀] with t level large
  obtain ⟨L, level, size⟩ := level
  exact ThreeXors.Bridge.cca_mono (secure t large L level)
    (Nat.cast_pos.1 ((Real.rpow_pos_of_pos two_pos _).trans_le (Nat.le_ceil _))) size

end LearningDnf
