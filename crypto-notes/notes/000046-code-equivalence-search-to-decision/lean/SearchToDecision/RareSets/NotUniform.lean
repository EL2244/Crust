import SearchToDecision.RareSets.Escape
import SearchToDecision.RareSets.FirstStep
import SearchToDecision.Invariants.Setting
import Shared.LinearAlgebra.GrowthTactic

/-!
# Near a rare stable set, uniformity fails (Lemma 11.4)

The first step provides a density on which the doubling can start, for the function `p = (a + 𝔼 a) / 2`. About `log log W`
stages suffice, so their losses are negligible next to `W`. The functions whose uniformity is used are `b` and the `T j p`,
which are invariants.
-/

noncomputable section
namespace SearchToDecision
open Complexity Filter
open Fintype (card)
namespace RareSets

variable {F : Type} [Field F] [Fintype F]

section
variable {ρ ι : Type} [Fintype ρ] [Fintype ι] {m : ℕ} {δ ς : ℝ} {a b : Matrix ρ ι F → ℝ} {Bad : Matrix ρ ι F → Prop}

/-- The average of `a` and its mean. -/
def lift (a : Matrix ρ ι F → ℝ) (x : Matrix ρ ι F) : ℝ := (a x + 𝔼 z, a z) / 2

theorem NearRareSet.floored (h : NearRareSet m δ ς a b) : Floored (𝔼 x, a x) (lift a) where
  mean_pos := h.mean_pos
  floor x := by rw [lift]; linarith [h.a_nonneg x]
  le_one x := by rw [lift]; linarith [h.a_le_one x, Law.ex_le_const (unif _) (φ := fun z => a z) h.a_le_one]
  mean := by simp only [lift, Law.ex_div_const, Law.ex_add, Law.ex_const]; ring

/-- The density with which the doubling starts. -/
theorem NearRareSet.first_density (h : NearRareSet m δ ς a b) (hq : 4 ≤ card F)
    (uniform : ∀ x, ¬Bad x → UniformAt (δ ^ 3) m b x) (avoids : massOn a Bad ≤ (𝔼 x, a x) / 4) :
    ∃ ν, StageDensity m (2 / (δ ^ 5) ^ 2) (δ ^ 4 / 2) (lift a) ν ∧ (∀ x, ν x ≤ a x) ∧ (𝔼 x, a x) / 4 ≤ 𝔼 x, ν x := by
  have δ_pos := h.δ_pos
  have below (x) : a x / 2 ≤ lift a x := by rw [lift]; linarith [h.mean_pos]
  have nonneg (x) : 0 ≤ a x / 2 := div_nonneg (h.a_nonneg x) zero_le_two
  refine ⟨_, .restrict (P := fun x => δ ^ 4 ≤ a x ∧ T m (fun z => ind (T m a z < (δ ^ 5) ^ 2)) x ≤ 1 / 2 ^ 11) nonneg below
    fun x ⟨large, returns⟩ => ⟨by linarith [below x], le_trans (T_mono m (fun z => ind_mono fun low => ?_) x) returns⟩,
    fun x => mul_ind_le (h.a_nonneg x) fun _ => half_le_self (h.a_nonneg x), ?_⟩
  · have small := low.trans_le (h.floored.le_one x)
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at small
    linarith [(T_div_const m a z 2).ge.trans (T_mono m below z)]
  · have most := h.most_return hq uniform
    rw [massOn] at most
    simp only [div_mul_eq_mul_div (a _), Law.ex_div_const]
    linarith

/-- Lemma 11.4 for arbitrary functions. The number `R` of stages must be large enough for the walk to mix, and small enough
that the losses `τ` of all stages stay below `1/δ`. -/
theorem NearRareSet.reaches (h : NearRareSet m δ ς a b) (hq : 4 ≤ card F) (hm : 0 < m) {τ : ℝ} {R : ℕ} (hR : 0 < R)
    (loss : 2 ^ 43 * ((card F : ℝ) ^ 3 * (2 ^ 14) ^ R) ≤ τ) (few : δ * τ ^ (R + 1) ≤ 1)
    (mixes : 1 < δ * (𝔼 x, a x) ^ 3 * 2 ^ 2 ^ R) (uniform_b : ∀ x, ¬Bad x → UniformAt (δ ^ 3) m b x)
    (uniform : ∀ j n, j ≤ 2 * (2 ^ R * m) → n ≤ 2 * (2 ^ R * m) → ∀ y, ¬Bad y →
      UniformAt (((𝔼 x, a x) / 2) ^ 3) n (T j (lift a)) y) : Reaches Bad m R a := by
  have δ_pos := h.δ_pos
  have α_pos := h.mean_pos
  -- Either `a` already has much mass where uniformity fails, or the first step gives a density to which Lemma 11.3 applies.
  rcases lt_or_ge ((𝔼 x, a x) / 4) (massOn a Bad) with hit | avoids
  · obtain ⟨R, rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
    exact ⟨a, h.a_nonneg, fun _ => le_rfl, by linarith only [α_pos], .inl ⟨0, by rw [T_zero]; linarith only [hit, α_pos]⟩⟩
  obtain ⟨ν, hν, below, mass⟩ := h.first_density hq uniform_b avoids
  have share : 𝔼 x, a x ≤ 2 ^ 14 * (𝔼 x, ν x) := by linarith only [mass, α_pos]
  have hp := h.floored
  have α_le := h.mean_le
  have one_le_q : (1 : ℝ) ≤ (card F : ℝ) ^ 3 := one_le_pow₀ (Nat.one_le_cast.2 (by omega))
  have one_le_C : (1 : ℝ) ≤ (2 ^ 14) ^ R := one_le_pow₀ (by norm_num)
  generalize (𝔼 x, a x) = α at α_pos α_le hp mass mixes uniform
  generalize hC : ((2 : ℝ) ^ 14) ^ R = C at loss one_le_C
  generalize hQ : (card F : ℝ) ^ 3 = Q at loss one_le_q
  have C_le : 8 * C ≤ τ := by grw [← loss, ← one_le_q]; linarith only [one_le_C]
  have hτ : 1 ≤ τ := by linarith only [C_le, one_le_C]
  refine large_values_escape hq (M := 2 ^ R * m) (w := α / 4 / C) hτ (by positivity) ?rare ?mixes hp hν le_rfl rfl ?mass ?factor
    ?high (fun j n hj hn => uniform j n (by omega) (by omega)) below share
  case rare =>
    rw [hQ]
    calc Q * (2 * α / τ) ≤ Q * (2 * α / (2 ^ 43 * (Q * C))) := by gcongr
      _ = _ := by field
  case mixes =>
    have δ_le : δ ≤ 1 / (8 * C) := by grw [le_div_iff₀ (by positivity), C_le, le_self_pow₀ hτ R.succ_ne_zero, few]
    have wider : 2 ^ R ≤ 2 ^ R * m := Nat.le_mul_of_pos_right _ hm
    rw [div_lt_iff₀ (by positivity)]
    calc 1 < δ * α ^ 3 * 2 ^ 2 ^ R := mixes
      _ ≤ 1 / (8 * C) * α ^ 3 * 2 ^ (2 ^ R * m) := by gcongr; norm_num
      _ = _ := by ring
  case mass => rwa [hC, mul_div_cancel₀ _ (by positivity)]
  case factor =>
    rw [one_le_div (by positivity), ← pow_mul]
    exact (pow_le_one₀ δ_pos.le (by linarith only [h.δ_le])).trans one_le_two
  case high =>
    have losses : δ * τ ^ R ≤ 1 / 4 := by
      grw [le_div_iff₀ four_pos, show 4 ≤ τ by linarith only [C_le, one_le_C], mul_assoc, ← pow_succ, few]
    calc _ ≤ (2 / (δ ^ 5) ^ 2) ^ 4 * (τ ^ 5) ^ R * (2 * (2 * δ ^ 49)) := by gcongr
      _ = 2 ^ 6 * δ ^ 4 * (δ * τ ^ R) ^ 5 := by field
      _ ≤ 2 ^ 6 * δ ^ 4 * (1 / 4) ^ 5 := by gcongr
      _ ≤ δ ^ 4 / 2 := by linarith only [pow_pos δ_pos 4]

end

/-- There is a number `R ≈ log log W` of stages. -/
theorem exists_stage_count (K : ℕ) {e : ℕ} (he : 0 < e) : ∀ᶠ W : ℕ in atTop,
    ∃ R > 0, (K ^ (R + 1)) ^ (R + 1) ≤ W ∧ W ^ e < 2 ^ 2 ^ R ∧ 2 ^ 2 ^ R ≤ (W ^ e) ^ 2 := by
  have grows (c : ℕ) : ∀ᶠ R : ℕ in atTop, c * ((R + 2) * (R + 2)) ≤ 2 ^ R := by growth
  obtain ⟨R₀, large⟩ := eventually_atTop.1 (grows (K * e))
  filter_upwards [eventually_ge_atTop (2 ^ 2 ^ R₀)] with W hW
  replace hW := hW.trans (Nat.le_self_pow he.ne' W)
  have log_ge : 2 ^ R₀ ≤ Nat.log 2 (W ^ e) := Nat.le_log_of_pow_le one_lt_two hW
  obtain ⟨R, hR, below, above⟩ : ∃ R ≥ R₀, 2 ^ 2 ^ R ≤ W ^ e ∧ W ^ e < 2 ^ 2 ^ (R + 1) :=
    ⟨Nat.log 2 (Nat.log 2 (W ^ e)), Nat.le_log_of_pow_le one_lt_two log_ge,
      Nat.pow_le_of_le_log (hW.trans_lt' (by positivity)).ne' (Nat.pow_log_le_self 2 (log_ge.trans_lt' (by positivity)).ne'),
      Nat.lt_pow_of_log_lt one_lt_two (Nat.lt_pow_succ_log_self one_lt_two _)⟩
  refine ⟨R + 1, R.succ_pos, (Nat.pow_le_pow_iff_left he.ne').1 ?_, above, ?_⟩
  · calc ((K ^ (R + 2)) ^ (R + 2)) ^ e ≤ (((2 ^ K) ^ (R + 2)) ^ (R + 2)) ^ e := by gcongr; exact Nat.lt_two_pow_self.le
      _ = 2 ^ (K * e * ((R + 2) * (R + 2))) := by ring
      _ ≤ W ^ e := (Nat.pow_le_pow_right two_pos (large R hR)).trans below
  · rw [pow_succ 2 R, pow_mul]
    gcongr

theorem uniformAt_mono {ρ ι : Type} [Fintype ρ] [Fintype ι] {θ θ' : ℝ} {m : ℕ} {f : Matrix ρ ι F → ℝ} {x : Matrix ρ ι F}
    (uniform : UniformAt θ m f x) (nonneg : 0 ≤ θ) (le : θ ≤ θ') : UniformAt θ' m f x :=
  le_trans uniform (pow_le_pow_left₀ nonneg le 4)

variable (F) in
/-- **Lemma 11.4 (a family that is not uniform).** If the invariant `a` lies near the rare invariant `b`, then `a` reaches the
set where one of a few invariants is not Gowers-uniform. -/
theorem not_uniform_near_rare_set [Bits F] (hq : 4 ≤ card F) (ω : ℕ) {m : ℕ} (hm : 0 < m) : ∃ c : ℕ, ∀ᶠ W : ℕ in atTop,
    ∀ (X : Setting F) (a b : X.Mat → ℝ) (B : Finset X.Col) (s ς : ℝ), X.Invariant a B s → X.Invariant b B s →
      NearRareSet m (1 / W) ς a b → (1 / W) ^ ω ≤ ς →
        ∃ (J : Type) (_ : Fintype J) (f : J → X.Mat → ℝ) (n : J → ℕ) (R : ℕ), card J ≤ W ^ 2 ∧ 2 ^ 40 * (2 ^ 14) ^ R ≤ W ∧
          (∀ i, X.Invariant (f i) B (s + 1)) ∧ (∀ i, 2 ^ n i ≤ W ^ c) ∧
            Reaches (fun Y => ∃ i, ¬UniformAt ((1 / W) ^ c) (n i) (f i) Y) m R a := by
  obtain ⟨c, hc⟩ : ∃ c, c = (3 * ω + 7) * 2 * (2 * m) := ⟨_, rfl⟩
  have c_ge : (3 * ω + 7) * 2 ≤ c := hc ▸ Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨c, ?_⟩
  filter_upwards [exists_stage_count (2 ^ 43 * card F ^ 3 * m * 2 ^ 14) (e := 3 * ω + 7) (by omega)]
  intro W ⟨R, hR, few, mixes, short⟩ X a b B s ς ha hb h ς_ge
  have loss : 2 ^ 43 * card F ^ 3 * m * (2 ^ 14) ^ R ≤ (2 ^ 43 * card F ^ 3 * m * 2 ^ 14) ^ (R + 1) :=
    (Nat.mul_le_mul (Nat.le_self_pow R.succ_ne_zero _) (Nat.pow_le_pow_right (by decide) R.le_succ)).trans (mul_pow ..).ge
  generalize (2 ^ 43 * card F ^ 3 * m * 2 ^ 14) ^ (R + 1) = τ at few loss
  have τ_le : τ ≤ W := (Nat.le_self_pow R.succ_ne_zero τ).trans few
  have loss₁ : 2 ^ 43 * (card F ^ 3 * (2 ^ 14) ^ R) ≤ τ := by grw [← loss, ← show 1 ≤ m from hm]; linarith only
  have loss₂ : 2 ^ 43 * ((2 ^ 14) ^ R * m) ≤ τ := by grw [← loss, ← show 1 ≤ card F by omega]; linarith only
  have widths : 2 ^ R * m ≤ (2 ^ 14) ^ R * m := by gcongr; norm_num
  have m_le : m ≤ 2 ^ R * m := Nat.le_mul_of_pos_left m (by positivity)
  have δ_pos := h.δ_pos
  have δ_le_one : (1 / W : ℝ) ≤ 1 := by linarith only [h.δ_le]
  have cancel : (1 / W : ℝ) * W = 1 := one_div_mul_cancel (one_div_pos.1 δ_pos).ne'
  generalize (1 / W : ℝ) = δ at *
  have α_ge : δ ^ 2 * δ ^ ω ≤ 𝔼 x, a x := by grw [ς_ge, h.frequent]
  -- The family consists of `b` and of the `T j (lift a)`, with all widths up to `L`.
  obtain ⟨L, hL⟩ : ∃ L, L = 2 * (2 ^ R * m) := ⟨_, rfl⟩
  have width_le {n} (hn : n ≤ L) : 2 ^ n ≤ W ^ c :=
    calc 2 ^ n ≤ (2 ^ 2 ^ R) ^ (2 * m) := by rw [← pow_mul, mul_left_comm, ← hL]; exact Nat.pow_le_pow_right two_pos hn
      _ ≤ W ^ c := by rw [hc, pow_mul W, pow_mul W]; exact Nat.pow_le_pow_left short _
  refine ⟨Option (Fin (L + 1) × Fin (L + 1)), inferInstance, fun i => i.elim b fun i => T i.1 (lift a),
    fun i => i.elim m fun i => i.2, R, ?count, ?stages, ?invariants, ?widths,
    h.reaches hq hm (τ := τ) hR (by exact_mod_cast loss₁) ?few ?mixes ?uniform_b ?uniform_lift⟩
  case count =>
    grw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, ← show L + 2 ≤ W by omega]
    linarith only
  case stages =>
    have := Nat.le_mul_of_pos_right ((2 ^ 14) ^ R) hm
    omega
  case invariants =>
    rintro (_ | i)
    · exact hb.mono (by linarith only)
    · exact (ha.half_add (.const (Law.abs_ex_le_const _ ha.abs_le) B ha.estimates.nonneg)).T i.1
  case widths =>
    rintro (_ | i)
    · exact width_le (show m ≤ L by omega)
    · exact width_le (Nat.le_of_lt_succ i.2.2)
  case few => grw [show (τ ^ (R + 1) : ℝ) ≤ W from mod_cast few, cancel]
  case mixes =>
    calc 1 = (δ * W) ^ (3 * ω + 7) := by rw [cancel, one_pow]
      _ = δ * (δ ^ 2 * δ ^ ω) ^ 3 * (W : ℝ) ^ (3 * ω + 7) := by ring
      _ < δ * (δ ^ 2 * δ ^ ω) ^ 3 * 2 ^ 2 ^ R := by gcongr _ * ?_; exact_mod_cast mixes
      _ ≤ _ := by gcongr
  case uniform_b =>
    exact fun x good => uniformAt_mono (not_not.1 (not_exists.1 good none)) (by positivity)
      (pow_le_pow_of_le_one δ_pos.le δ_le_one (by omega))
  case uniform_lift =>
    refine fun j n hj hn x good => uniformAt_mono (not_not.1 (not_exists.1 good (some (⟨j, by omega⟩, ⟨n, by omega⟩))))
      (by positivity) ?_
    calc δ ^ c ≤ δ ^ (3 * ω + 9) := pow_le_pow_of_le_one δ_pos.le δ_le_one (by omega)
      _ = (δ * (δ ^ 2 * δ ^ ω)) ^ 3 := by ring
      _ ≤ (1 / 2 * 𝔼 x, a x) ^ 3 := by gcongr; linarith only [h.δ_le]
      _ = _ := by ring

end RareSets

end SearchToDecision
