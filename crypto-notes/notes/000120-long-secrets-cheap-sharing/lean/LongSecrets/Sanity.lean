import Shared.Probability.PMF
import LongSecrets.Limits
import LongSecrets.Main
/-!
# Tests of the definitions

The definitions allow what they should and forbid what they should. Nothing here is used in the proofs.
-/
namespace LongSecrets
open Finset Filter Topology
variable {n : ℕ} {S : Type}

/-- There are 19 access structures on three parties: the 20 monotone Boolean functions, less the one that is always true. -/
theorem card_accessStructure_three : Nat.card (AccessStructure 3) = 19 := by
  let e : AccessStructure 3 ≃ {Γ : Family 3 // ∅ ∉ Γ ∧ ∀ ⦃A B⦄, A ⊆ B → A ∈ Γ → B ∈ Γ} :=
    { toFun Γ := ⟨Γ.authorized, Γ.empty_notMem, Γ.isUpperSet⟩, invFun Γ := ⟨Γ.1, Γ.2.1, Γ.2.2⟩ }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide +kernel

/-- "Almost all" is a matter of counting. -/
theorem almostAll_iff_tendsto_card {P : ∀ n, AccessStructure n → Prop} :
    AlmostAll P ↔ Tendsto (fun n => (Nat.card {Γ // P n Γ} / Nat.card (AccessStructure n) : ℝ)) atTop (𝓝 1) := by
  simp only [AlmostAll, pr_unif']

/-- A property and its negation cannot both hold for almost all access structures. -/
theorem AlmostAll.not_almostAll_not {P : ∀ n, AccessStructure n → Prop} (h : AlmostAll P) : ¬AlmostAll fun n Γ => ¬P n Γ := by
  simp only [AlmostAll, Law.pr_not]
  exact fun h' => by simpa using tendsto_nhds_unique h' (Tendsto.const_sub 1 h)

/-- "Any `t` of the parties" has only one size in doubt. -/
theorem threshold_isMultislice {t : ℕ} (pos : 1 ≤ t) (le : t ≤ n) {Γ : AccessStructure n} (hΓ : ∀ A, A ∈ Γ ↔ t ≤ #A) :
    Γ.IsMultislice t t :=
  ⟨⟨pos, le_rfl, le⟩, fun A small hA => small.not_ge ((hΓ A).1 hA), fun A large => (hΓ A).2 large.le⟩

/-- "Any set that contains party `i`" has all the sizes from `1` to `n - 1` in doubt. -/
theorem dictator_wide {i : Fin n} {Γ : AccessStructure n} (hΓ : ∀ A, A ∈ Γ ↔ i ∈ A) {a b : ℕ} (h : Γ.IsMultislice a b) :
    a = 1 ∧ n ≤ b + 1 := by
  have small := mt (h.small {i}) (not_not.2 ((hΓ _).2 (mem_singleton_self i)))
  have large := mt (fun large => (hΓ _).1 (h.large {i}ᶜ large)) (by simp)
  have := h.range
  rw [card_singleton] at small
  rw [card_compl, card_singleton, Fintype.card_fin] at large
  omega

/-- Privacy, in terms of Mathlib's probability mass functions. -/
theorem Scheme.privateFor_iff_map_uniform (σ : Scheme n S) [Fintype σ.Coins] (B : Finset (Fin n)) : σ.PrivateFor B ↔
    ∀ s s', (PMF.uniformOfFintype σ.Coins).map (σ.view B s) = (PMF.uniformOfFintype σ.Coins).map (σ.view B s') := by
  simp only [PrivateFor, ← Law.toPMF_injective.eq_iff, law, Law.toPMF_map, Law.toPMF_unif]

/-- Whatever shares a private set holds, they are consistent with every secret. -/
theorem Scheme.PrivateFor.consistent {σ : Scheme n S} {B : Finset (Fin n)} (h : σ.PrivateFor B) (s₀ : S) (r₀ : σ.Coins) (s : S) :
    ∃ r, σ.view B s r = σ.view B s₀ r₀ := exists_eq_of_law_eq (h s₀ s) r₀

/-- No set both recovers the secret and learns nothing. -/
theorem Scheme.Reconstructs.not_privateFor {σ : Scheme n S} {A : Finset (Fin n)} (h : σ.Reconstructs A) : ¬σ.PrivateFor A := by
  intro hidden
  obtain ⟨recover, correct⟩ := h
  obtain ⟨r₀⟩ := σ.nonemptyCoins
  have : Subsingleton S := ⟨fun s s₀ => by
    obtain ⟨r, same⟩ := hidden.consistent s₀ r₀ s
    rw [← correct s r, same, correct]⟩
  exact absurd (σ.two_secrets.trans (Finite.card_le_one_iff_subsingleton.2 this)) (by decide)

/-- **The bound of Karnin, Greene and Hellman.** If some set is authorized, then every scheme, multilinear or not, has ratio at
least `1`. -/
theorem Scheme.Realizes.one_le_ratio {σ : Scheme n S} {Γ : AccessStructure n} (h : σ.Realizes Γ) {A : Finset (Fin n)} (hA : A ∈ Γ) :
    1 ≤ σ.ratio := by
  induction A using Finset.induction_on with
  | empty => exact absurd hA Γ.empty_notMem
  | insert i B _ ih =>
    by_cases hB : B ∈ Γ
    · exact ih hB
    -- Fix the shares of `B`. Every secret is still possible, and the share of `i` tells them apart.
    have two := σ.two_secrets
    obtain ⟨⟨s₀⟩, -⟩ := Nat.card_pos_iff.1 (show 0 < Nat.card S by omega)
    obtain ⟨r₀⟩ := σ.nonemptyCoins
    choose r same using (h.2 B hB).consistent s₀ r₀
    obtain ⟨recover, correct⟩ := h.1 _ hA
    have injective : Function.Injective fun s => σ.share s (r s) i := fun s s' e => by
      rw [← correct s (r s), ← correct s' (r s')]
      refine congrArg recover (funext fun ⟨p, hp⟩ => ?_)
      rcases mem_insert.1 hp with rfl | hpB
      exacts [e, congrFun ((same s).trans (same s').symm) ⟨p, hpB⟩]
    have : bits S ≤ bits (σ.Share i) :=
      Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.2 (by omega)) (Nat.cast_le.2 (Nat.card_le_card_of_injective _ injective))
    exact (le_mul_iff_one_le_left σ.bits_pos).1 (this.trans (σ.bits_le le_rfl i))

/-- Shamir's scheme meets that bound for "any `t` of the parties". -/
theorem threshold_has_ratio_one (F : Type) [Field F] [Finite F] {L t : ℕ} (hL : L ≠ 0) (room : n < Nat.card F ^ L)
    {Γ : AccessStructure n} (hΓ : ∀ A, A ∈ Γ ↔ t ≤ #A) : HasScheme F Γ L 1 := by
  replace room : Fintype.card (Fin n) < Nat.card F ^ L := by rwa [Fintype.card_fin]
  have ht : 1 ≤ t := not_le.1 (mt (hΓ ∅).2 Γ.empty_notMem)
  exact hasScheme_iff.2 ⟨hL, zero_le_one, .shamir F L univ t,
    ⟨fun A hA => LinearScheme.reveals_shamir room ht (by simpa [hΓ] using hA),
      fun B hB => LinearScheme.hides_shamir room (by simpa [hΓ] using hB)⟩,
    fun i => by simpa using LinearScheme.size_shamir_le hL i⟩

/-- A scheme in which the share is the product of the two bits of the secret. -/
def productScheme : Scheme 1 (Fin 2 → ZMod 2) where
  two_secrets := by simp
  Coins := Unit
  Share _ := ZMod 2
  share s _ _ := s 0 * s 1

/-- It is not multilinear, however the coins and the shares are made into vector spaces. -/
theorem productScheme_not_multilinear : ¬productScheme.IsMultilinear := by
  rintro ⟨_, _, _, _, linear⟩
  have zero := (linear 0).map_zero
  have add := (linear 0).map_add (![1, 0], 0) (![0, 1], 0)
  have first : productScheme.share ![1, 0] 0 0 = 0 := .trans (by rfl) zero
  have second : productScheme.share ![0, 1] 0 0 = 0 := .trans (by rfl) zero
  rw [first, second, add_zero, ← zero] at add
  exact absurd add (by decide : ¬(1 : ZMod 2) = 0)

/-- Party `0` gets the secret `s`, and the other two get `r` and `s + r`. -/
def leakyScheme : Scheme 3 (ZMod 2) where
  two_secrets := by simp
  Coins := ZMod 2
  Share _ := ZMod 2
  share s r := ![s, r, s + r]

/-- For "any set that contains party `0`" and sets of size `1`, it has margin `0` but not margin `1`. So the step gains something. -/
theorem leakyScheme_margin {Γ : AccessStructure 3} (hΓ : ∀ A, A ∈ Γ ↔ 0 ∈ A) :
    leakyScheme.HasMargin Γ univ 1 0 ∧ ¬leakyScheme.HasMargin Γ univ 1 1 := by
  refine ⟨⟨by simp, fun A _ hA _ => ⟨fun w => w ⟨0, (hΓ A).1 hA⟩, fun _ _ => rfl⟩, fun B _ hB size s s' => ?_⟩, fun h => ?_⟩
  · have shift : ∀ B : Finset (Fin 3), 0 ∉ B → #B ≤ 1 → ∀ s s' : ZMod 2, ∃ c : ZMod 2, ∀ r, ∀ i ∈ B,
        ![s, c + r, s + (c + r)] i = ![s', r, s' + r] i := by decide
    obtain ⟨c, same⟩ := shift B (mt (hΓ B).2 hB) size s s'
    exact (law_comp (law_add_left c) _).symm.trans (law_congr fun r => funext fun i => same r i i.2)
  · refine Scheme.Reconstructs.not_privateFor ?_ (h.privateFor {1, 2} (subset_univ _) (by simp [hΓ]) (by simp))
    exact ⟨fun w : ↥({1, 2} : Finset (Fin 3)) → ZMod 2 => w ⟨2, by simp⟩ - w ⟨1, by simp⟩, add_sub_cancel_right⟩

/-- The hypotheses of the step can be met, with a polynomial ratio, by roll calls for any access structure. -/
theorem step_applies {n j : ℕ} (hj : 1 ≤ j) (hn : j < n) (Γ : AccessStructure n) :
    ∃ S : Type, IsPrimePow (Nat.card S) ∧ n < Nat.card S ∧
      ∀ i, ∃ σ : Scheme n S, σ.HasMargin Γ (univ.erase i) j 0 ∧ σ.ratio ≤ n * 4 + 1 := by
  obtain ⟨L, hL, protocol⟩ : ∃ L ≥ n, HasProtocol (ZMod 2) Γ.predicate L (4 : ℕ) :=
    ⟨_, (Nat.le_sub_one_of_lt n.lt_two_pow_self).trans Nat.lt_two_pow_self.le, protocols_for_longer_secret n (by omega) _ _⟩
  have size : Nat.card (Fin L → ZMod 2) = 2 ^ L := by rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  have room : n < 2 ^ L := Nat.lt_of_le_of_lt hL L.lt_two_pow_self
  refine ⟨Fin L → ZMod 2, size ▸ Nat.prime_two.isPrimePow.pow (by omega), size ▸ room, fun i => ?_⟩
  obtain ⟨σ, -, margin, ratio⟩ := scheme_with_margin (ZMod 2) n 4 L Γ (by omega) (by omega) (by rwa [Nat.card_zmod]) protocol
    (univ.erase i) j 0 hj (by simp; omega)
  exact ⟨σ, margin, by simpa using ratio⟩

/-- A CDS protocol is a protocol for only one function. -/
theorem Protocol.IsFor.unique {ι : Type} {X : ι → Type} {π : Protocol X S} {f g : (∀ i, X i) → Bool}
    (hf : π.IsFor f) (hg : π.IsFor g) : f = g := by
  have key {f g} (hf : π.IsFor f) (hg : π.IsFor g) (x) (yes : f x = true) : g x = true := by
    by_contra no
    obtain ⟨recover, correct⟩ := hf.1 x yes
    obtain ⟨r₀⟩ := π.nonemptyCoins
    have : Subsingleton S := ⟨fun s s₀ => by
      obtain ⟨r, same⟩ := exists_eq_of_law_eq (hg.2 x (by simpa using no) s₀ s) r₀
      rw [← correct s r, same, correct]⟩
    exact absurd (π.two_secrets.trans (Finite.card_le_one_iff_subsingleton.2 this)) (by decide)
  exact funext fun x => Bool.eq_iff_iff.2 ⟨key hf hg x, key hg hf x⟩

/-- Every function has a protocol for a secret of one bit, so the hypotheses of `MultisliceFromOneBitProtocol` can be met. -/
theorem exists_one_bit_protocol (hn : 1 ≤ n) (f : (Fin n → Bool) → Bool) :
    ∃ π : Protocol (fun _ : Fin n => Bool) Bool, π.IsFor f := by
  obtain ⟨π, -, isFor, -⟩ := protocols_for_longer_secret n hn (ZMod 2) f
  refine ⟨{ two_secrets := by simp, Coins := π.Coins, Message := π.Message
            encode := fun i a s => π.encode i a fun _ => if s then 1 else 0 }, fun x hx => ?_, fun x hx s s' => isFor.2 x hx _ _⟩
  obtain ⟨recover, correct⟩ := isFor.1 x hx
  refine ⟨fun m => recover m 0 = 1, fun s r => ?_⟩
  refine Eq.trans (congrArg (fun t => decide (t 0 = 1)) (correct (fun _ => if s then 1 else 0) r)) ?_
  cases s <;> rfl

/-- If the referee ever learns the secret, then the messages together are at least as long as the secret. -/
theorem Protocol.IsFor.one_le_card_mul_ratio {ι : Type} [Fintype ι] {X : ι → Type} {π : Protocol X S} {f : (∀ i, X i) → Bool}
    (h : π.IsFor f) {x : ∀ i, X i} (hx : f x = true) : 1 ≤ Fintype.card ι * π.ratio := by
  obtain ⟨recover, correct⟩ := h.1 x hx
  obtain ⟨r⟩ := π.nonemptyCoins
  have two := π.two_secrets
  obtain ⟨⟨s⟩, -⟩ := Nat.card_pos_iff.1 (show 0 < Nat.card S by omega)
  have (i : ι) : Nonempty (π.Message i) := ⟨π.view x s r i⟩
  have pos : 0 < bits S := Real.logb_pos one_lt_two (Nat.one_lt_cast.2 two)
  have total : bits S ≤ ∑ i, bits (π.Message i) := by
    refine (Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.2 (by omega)) (Nat.cast_le.2
      (Nat.card_le_card_of_injective (π.view x · r) (Function.LeftInverse.injective (correct · r))))).trans_eq ?_
    rw [Nat.card_pi, Nat.cast_prod]
    exact Real.logb_prod _ _ fun i _ => Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [← div_self pos.ne', ← nsmul_eq_mul]
  exact (div_le_div_of_nonneg_right total pos.le).trans ((sum_div ..).trans_le
    (sum_le_card_nsmul _ _ _ fun i _ => Finite.le_ciSup (fun i => bits (π.Message i) / bits S) i))

/-- The hypothesis of `SecretMustBeLong` is met: almost every access structure has a multilinear scheme with ratio `n⁶`. -/
theorem almostAll_hasScheme : AlmostAll fun n Γ => ∃ L, HasScheme (ZMod 2) Γ L (n ^ 6) := by
  obtain ⟨C, h⟩ := headline
  refine h.mono ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop C] with n hn Γ schemes
  exact ⟨_, (schemes _ le_rfl).mono (by rw [pow_succ' (n : ℝ) 5]; gcongr)⟩

/-- The conclusion of `Headline` fails for a secret of one bit, whatever the polynomial. -/
theorem almostAll_not_hasScheme_one (d : ℕ) : AlmostAll fun n Γ => ¬HasScheme (ZMod 2) Γ 1 (n ^ d) := by
  refine (secret_must_be_long (1 / 4) (by norm_num) d).mono ?_
  filter_upwards [eventually_gt_atTop 0] with n hn Γ long scheme
  refine (long _ 1 scheme).not_gt ?_
  rw [show bits (Fin 1 → ZMod 2) = 1 by simp [bits]]
  exact Real.one_lt_rpow one_lt_two (by positivity)

/-- The protocols need their long secret too: with a secret of `n` bits, no polynomial ratio serves all functions. -/
theorem not_all_hasProtocol (d : ℕ) :
    ¬∀ᶠ n : ℕ in atTop, ∀ f : (Fin n → Bool) → Bool, HasProtocol (ZMod 2) f n (n ^ d : ℕ) := fun protocols => by
  refine AlmostAll.not_almostAll_not (P := fun n Γ => HasScheme (ZMod 2) Γ n (n ^ (d + 5))) (almostAll_narrow.mono ?_)
    ((secret_must_be_long (1 / 4) (by norm_num) (d + 5)).mono ?_)
  · have ratio : ∀ᶠ n : ℕ in atTop, 2 * n ^ 3 * (n * (n ^ d : ℕ) + 1) + 1 ≤ (n : ℝ) ^ (d + 5) := by push_cast; growth
    filter_upwards [protocols, ratio, eventually_ge_atTop 2] with n protocols ratio hn Γ ⟨a, b, hΓ, width⟩
    refine (multislice_from_protocol _ n _ n Γ hn (Nat.one_le_pow _ _ (by omega)) (by simpa using n.lt_two_pow_self)
      (protocols _) a b hΓ).mono (le_trans ?_ ratio)
    gcongr
    exacts [Nat.one_le_cast.2 (by omega), by split_ifs at width <;> omega]
  · have short : ∀ᶠ n : ℕ in atTop, n + 1 ≤ (2 : ℝ) ^ ((1 / 2 - 1 / 4 : ℝ) * n) := by growth
    filter_upwards [short] with n short Γ long scheme
    linarith [long _ n scheme, show bits (Fin n → ZMod 2) = n by simp [bits, Real.logb_pow]]

/-! ## The headline with every definition unfolded -/

/-- A multilinear scheme in coordinates. The coins and the shares are vectors, a share has at most `c L` entries, and privacy is a
count of the coins that give the same shares. -/
theorem hasScheme_iff_coordinates {F : Type} [Field F] [Finite F] {Γ : AccessStructure n} {L : ℕ} {c : ℝ} (hL : L ≠ 0) :
    HasScheme F Γ L c ↔ ∃ (ρ m : ℕ) (share : Fin n → (Fin L → F) × (Fin ρ → F) →ₗ[F] Fin m → F), m ≤ c * L ∧
      (∀ A ∈ Γ, ∀ s r s' r', (∀ i ∈ A, share i (s, r) = share i (s', r')) → s = s') ∧
      ∀ B ∉ Γ, ∀ s s' (w : Fin n → Fin m → F),
        Nat.card {r // ∀ i ∈ B, share i (s, r) = w i} = Nat.card {r // ∀ i ∈ B, share i (s', r) = w i} := by
  rw [hasScheme_iff]
  constructor
  · rintro ⟨-, hc, σ, realizes, size⟩
    let e := (Module.finBasis F σ.Coins).equivFun.symm
    have injective (i) : Function.Injective (pad F (σ.Share i) (Fin ⌊c * L⌋₊ → F)) :=
      pad_injective ((Nat.le_floor (size i)).trans (Module.finrank_fin_fun F).ge)
    refine ⟨_, _, fun i => pad F _ (Fin ⌊c * L⌋₊ → F) ∘ₗ σ.share i ∘ₗ LinearMap.id.prodMap e.toLinearMap,
      Nat.floor_le (by positivity), fun A hA s r s' r' same => sub_eq_zero.1 (realizes.1 A hA _ (e r - e r') fun i hi => ?_),
      fun B hB s s' w => ?_⟩
    · exact (map_sub (σ.share i) (s, e r) (s', e r')).trans (sub_eq_zero.2 (injective i (same i hi)))
    · obtain ⟨t, zero⟩ := realizes.2 B hB (s' - s)
      refine Nat.card_congr ((Equiv.addRight (e.symm t)).subtypeEquiv fun r => forall₂_congr fun i hi => ?_)
      have : σ.share i (s', e r + t) = σ.share i (s, e r) := by
        rw [show (s', e r + t) = (s, e r) + (s' - s, t) by simp, map_add, zero i hi, add_zero]
      simp [this]
  · rintro ⟨ρ, m, share, size, reveals, hides⟩
    refine ⟨hL, nonneg_of_mul_nonneg_left (m.cast_nonneg.trans size) (by positivity),
      { Coins := Fin ρ → F, Share := fun _ => Fin m → F, share := share },
      ⟨fun A hA s r zero => reveals A hA s r 0 0 fun i hi => (zero i hi).trans (map_zero (share i)).symm, fun B hB s => ?_⟩,
      fun i => (Nat.cast_inj.2 (Module.finrank_fin_fun F)).trans_le size⟩
    have : Nonempty {r // ∀ i ∈ B, share i (0, r) = (0 : Fin n → Fin m → F) i} := ⟨0, fun i _ => map_zero (share i)⟩
    obtain ⟨r, hr⟩ := (Nat.card_pos_iff.1 (Nat.card_pos.trans_eq (hides B hB 0 s 0))).1
    exact ⟨r, hr⟩

/-- **Theorem 1.1 in Mathlib's terms alone.** -/
theorem headline_unfolded : ∃ C : ℝ, Tendsto (fun n : ℕ =>
    (Nat.card {Γ : Set (Finset (Fin n)) // (∅ ∉ Γ ∧ IsUpperSet Γ) ∧ ∀ ℓ ≥ (4 * n) ^ n,
        ∃ (ρ m : ℕ) (share : Fin n → (Fin ℓ → ZMod 2) × (Fin ρ → ZMod 2) →ₗ[ZMod 2] Fin m → ZMod 2), m ≤ C * n ^ 5 * ℓ ∧
          (∀ A ∈ Γ, ∀ s r s' r', (∀ i ∈ A, share i (s, r) = share i (s', r')) → s = s') ∧
          ∀ B ∉ Γ, ∀ s s' (w : Fin n → Fin m → ZMod 2),
            Nat.card {r // ∀ i ∈ B, share i (s, r) = w i} = Nat.card {r // ∀ i ∈ B, share i (s', r) = w i}} /
      Nat.card {Γ : Set (Finset (Fin n)) // ∅ ∉ Γ ∧ IsUpperSet Γ} : ℝ)) atTop (𝓝 1) := by
  obtain ⟨C, h⟩ := headline
  refine ⟨C, (almostAll_iff_tendsto_card.1 h).congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  let e : AccessStructure n ≃ {Γ : Set (Finset (Fin n)) // ∅ ∉ Γ ∧ IsUpperSet Γ} :=
    { toFun Γ := ⟨Γ.authorized, Γ.empty_notMem, Γ.isUpperSet⟩
      invFun Γ := ⟨Γ.1.toFinite.toFinset, by simpa using Γ.2.1, by simpa using Γ.2.2⟩
      left_inv _ := by simp, right_inv _ := by simp }
  rw [Nat.card_congr e, Nat.card_congr ((e.subtypeEquiv fun Γ => ?_).trans (Equiv.subtypeSubtypeEquivSubtypeInter _ _))]
  exact forall₂_congr fun ℓ hℓ => hasScheme_iff_coordinates (lt_of_lt_of_le (by positivity) hℓ).ne'

end LongSecrets
