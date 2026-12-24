import BlockCiphers.Standard.Translation.Encryption
import BlockCiphers.SumsOfProducts
import LearningDnf.Encryption
import Mod2Mod3.ShortKeys.CircularSecurity

/-! # Inputs that depend on the key

Many keys cannot share such inputs, so there is no lookup matrix. But the key is short, so we can turn the normal form around:
the pointers are parities of the key, and the tables are computed from the inputs and may be published. Pseudorandom values
are then the outputs of a lookup generator with a single key.

That such a generator and a hard hint problem give encryption is `LearningDnf.encryption_of_generators`. It contains the
paper's Fact 12.4 together with the general construction. -/

noncomputable section
namespace Mod2Mod3
open Pke Filter Function
open BlockCiphers.Standard (PKE pke_of_encryptionExists)

/-- F is a sum of at most 2^b products of at most b factors. Each factor has size 2^b and sees the key only through a pointer
of at most b bits. -/
def PointersInKey {n p : ℕ} (F : V n → V p → F2) (b : ℕ) : Prop :=
  ∃ (m K σ : ℕ) (pointer : Fin K → V n → V σ) (χ : V m → Fin K → V σ × V p → F2), m ≤ b ∧ K ≤ b ∧ σ ≤ b ∧
    (∀ μ a, HasCirc (χ μ a) (2 ^ b)) ∧ ∀ k x, F k x = ∑ μ, ∏ a, χ μ a (pointer a k, x)

/-- The normal form (Fact 11.9), with the key as its first argument. -/
theorem pointersInKey_of_layered (r c : ℕ) : ∃ s₀ : ℝ, 11 / 12 ≤ s₀ ∧ s₀ < 1 ∧ ∀ᶠ n : ℕ in atTop,
    ∀ {p : ℕ} {F : V n → V p → F2}, p ≤ n ^ c → InClass (uncurry F) r c n → PointersInKey F ⌊(n : ℝ) ^ s₀⌋₊ := by
  obtain ⟨e, K₀, e_pos, normalForm⟩ := BlockCiphers.SumsOfProducts.normal_form r (12 * c + 13)
  replace e_pos : (0 : ℝ) < e := Nat.cast_pos.2 e_pos
  have c_nonneg : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  -- The pointers have at most n^(1 - 1/12e) bits.
  obtain ⟨s₀, above, upper⟩ := exists_between (max_lt (show (11 / 12 : ℝ) < 1 by norm_num)
    (show ((e : ℝ) - 1 / 12) / e < 1 by rw [div_lt_one e_pos]; linarith))
  rw [max_lt_iff, div_lt_iff₀ e_pos] at above
  obtain ⟨lower, saving⟩ := above
  refine ⟨s₀, lower.le, upper, ?_⟩
  have K_up := upExp_ceil_rpow (β := 1 / 12) (by norm_num)
  have K_low : LowExp (fun n => ⌈(n : ℝ) ^ (1 / 12 : ℝ)⌉₊) (1 / 12) :=
    (lowExp_floor_rpow (by norm_num)).of_le (.of_forall fun _ => Nat.floor_le_ceil _)
  have b_up := upExp_floor_rpow (β := s₀) (by linarith)
  have b_low := lowExp_floor_rpow (β := s₀) (by linarith)
  filter_upwards [(UpExp.const K₀).eventually_le K_low (by norm_num), K_up.eventually_le LowExp.id (by norm_num),
    UpExp.id.eventually_le (K_low.pow (12 * c + 13)) (by push_cast; linarith),
    (UpExp.id.pow c).eventually_le (K_low.pow (12 * c + 13)) (by push_cast; linarith),
    (UpExp.id.pow e).eventually_lt ((b_low.pow e).mul K_low) (by linarith),
    K_up.eventually_le b_low (by linarith), (K_up.pow 2).eventually_le b_low (by push_cast; linarith),
    ((K_up.pow 3).const_mul 8).eventually_le b_low (by push_cast; linarith),
    ((b_up.add_max (UpExp.id.pow c)).add_max (.const 2)).eventually_le_two_pow (K_low.pow 3) (by norm_num)]
    with n K_large K_le n_le width saving factors terms size small p F narrow layered
  unfold InClass at layered
  generalize ⌈(n : ℝ) ^ (1 / 12 : ℝ)⌉₊ = K at *
  generalize ⌊(n : ℝ) ^ s₀⌋₊ = b at *
  obtain ⟨σ, short, view, normalForm⟩ := normalForm K K_large n K_le n_le
  replace short : σ ≤ b := not_lt.1 fun lt =>
    not_le.2 saving ((Nat.mul_le_mul_right K (Nat.pow_le_pow_left lt.le e)).trans short)
  obtain ⟨χ, programs, form, -⟩ := normalForm p (narrow.trans width) _ (layered.mono le_rfl width le_rfl)
  refine ⟨K ^ 2, K, σ, fun a => view a, χ, terms, factors, short,
    fun μ a => (programs μ a).hasCirc.mono (le_trans ?_ (Nat.pow_le_pow_right two_pos size)), form⟩
  simp only [len_prod, len_fun, len_F2, Fintype.card_fin, pow_mul']
  generalize 2 ^ K ^ 3 = T at small ⊢
  obtain ⟨two, σ_le, p_le⟩ : 2 ≤ T ∧ σ ≤ T ∧ p ≤ T := by omega
  monomial_bound two

/-- Equation (12.1). The table for an output lists the values of all factors at its inputs, for all values of the pointers.
Each entry is cheap to compute from the inputs, so showing the tables does no harm. -/
theorem PseudorandomSums.lookupGenerator {n p ν Λ b b' L : ℕ} {F : V n → V p → F2} (values : PseudorandomSums F ν Λ)
    (form : PointersInKey F b) (few : ν ≤ 2 ^ b) (order : b + b < b') (level : L + b + 2 ≤ Λ) :
    LearningDnf.HasLookupGenerator L b' b' L := by
  obtain ⟨m, K, σ, pointer, χ, terms, factors, short, cheap, form⟩ := form
  let tables (x : Fin (2 ^ Λ) → Fin ν → V p) (ρ : Fin (2 ^ Λ)) (i : Fin ν × V m) (a : Fin K) (π : V σ) : F2 :=
    χ i.2 a (π, x ρ i.1)
  have entries : LocalCirc tables (2 ^ b) := .pi fun ρ => .pi fun i => .pi fun a => .pi fun π =>
    ((cheap i.2 a).comp_proj (f := fun x : Fin (2 ^ Λ) → Fin ν → V p => (π, x ρ i.1)) (by fun_prop)).localCirc
  have random := values.pseudorandomGiven.weaken (L' := L) entries injective_id (le_trans (by
    have := Nat.two_pow_pos L
    have := Nat.two_pow_pos b
    rw [pow_add, pow_add]
    nlinarith) (Nat.pow_le_pow_right two_pos level))
  have generator : LearningDnf.LookupGenerator (Fin (2 ^ Λ)) (Fin ν × V m) (Fin K) (V σ) L :=
    { Ω := .of values.Ω
      pointer := fun ω i a => pointer a (values.key ω i.1)
      table := fun ω => tables (values.input ω)
      random := by
        simp only [form] at random
        simp only [Fintype.sum_prod_type]
        exact random }
  have : Nonempty (Fin b') := ⟨⟨0, by omega⟩⟩
  refine generator.resize (by simpa using Nat.pow_le_pow_right two_pos (by omega : L ≤ Λ)) ?_ (by simp; omega)
    (by simpa using Nat.pow_le_pow_right two_pos (by omega : σ ≤ b')) le_rfl
  simpa using (Nat.mul_le_mul_right (2 ^ m) few).trans
    ((pow_add ..).ge.trans (Nat.pow_le_pow_right two_pos (by omega : b + m ≤ b')))

/-- Theorem 12.2, for a hard distribution of keys. -/
theorem encryption_of_short_keys (r c : ℕ) : ∃ s₀ : ℝ, 11 / 12 ≤ s₀ ∧ s₀ < 1 ∧ ∀ {s β : ℝ} {q : ℕ}, s₀ < s → β < s / s₀ →
    (∀ᶠ n : ℕ in atTop, HardShortKey r c q s n) → PKE β := by
  obtain ⟨s₀, lower, upper, pointers⟩ := pointersInKey_of_layered r c
  refine ⟨s₀, lower, upper, fun {s β q} above β_lt hard => ?_⟩
  have s₀_pos : 0 < s₀ := by linarith
  have s_pos := s₀_pos.trans above
  obtain ⟨γ, one_lt, β_lt_γ, γ_lt⟩ := exists_margin s₀_pos above β_lt
  have γ_pos := one_pos.trans one_lt
  -- For pointers of b bits and security 2^(b^γ) we use keys of n ≈ b^θ bits, where γ/s < θ < 1/s₀.
  obtain ⟨θ, θ_gt, θ_lt⟩ := exists_between (show γ / s < 1 / s₀ by rwa [div_lt_div_iff₀ s_pos s₀_pos, one_mul])
  have θ_pos := (div_pos γ_pos s_pos).trans θ_gt
  rw [div_lt_iff₀' s_pos] at θ_gt
  rw [lt_div_iff₀ s₀_pos, mul_comm] at θ_lt
  have generators : LearningDnf.LookupGenerators γ := by
    obtain ⟨n, n_up, n_low⟩ := exists_lengths θ_pos
    have b_up := (upExp_floor_rpow s₀_pos.le).comp n_up s₀_pos.le θ_pos.le
    have Λ_up := ((upExp_floor_rpow γ_pos.le).add (b_up.mono (θ_lt.trans one_lt).le)).add_const γ_pos.le 2
    filter_upwards [(n_low.tendsto θ_pos).eventually (hard.and pointers), n_low.eventually_pos,
      ((n_up.pow q).mul (Λ_up.const_mul 2)).eventually_le_two_pow ((lowExp_floor_rpow s₀_pos.le).comp n_low s₀_pos θ_pos)
        (mul_pos s₀_pos θ_pos),
      (b_up.add b_up).eventually_lt LowExp.id θ_lt,
      (Λ_up.const_mul 30).eventually_le ((lowExp_floor_rpow s_pos.le).comp n_low s_pos θ_pos) θ_gt]
      with b ⟨⟨p, F, Ω, Coins, _, _, _, _, key, input, narrow, layered, hard⟩, pointers⟩ n_pos few order secure
    obtain ⟨values⟩ := pseudorandom_values (Nat.pow_pos n_pos) (Nat.succ_pos _)
      (few.trans (Nat.pow_le_pow_right two_pos (by omega)))
      (hard.mono (Nat.pow_le_pow_right two_pos secure) (by rw [Nat.cast_pow]))
    exact values.lookupGenerator (pointers narrow layered) few order le_rfl
  obtain ⟨β', above, below⟩ := exists_between (max_lt γ_pos β_lt_γ)
  rw [max_lt_iff] at above
  have hints := hints_of_short_keys hard one_lt (by nlinarith)
  exact (pke_of_encryptionExists above.1 (LearningDnf.encryption_of_generators one_lt hints generators below)).mono above.2.le

end Mod2Mod3
