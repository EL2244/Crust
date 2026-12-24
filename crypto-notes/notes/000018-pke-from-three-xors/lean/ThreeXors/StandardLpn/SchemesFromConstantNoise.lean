import ThreeXors.StandardLpn.ObjectsFromConstantNoise
import ThreeXors.StandardLpn.QuasiPolynomialObfuscation

/-! # Schemes from LPN at a constant noise rate

LPN at a constant rate gives encryption and obfuscation (`constant_rate_of_steps`). For dimension 2^x, the general
construction is run in a setting that grows with x. Sufficient quasi-polynomial hardness gives polynomial-time
encryption secure against chosen-ciphertext attacks, and subexponential hardness gives obfuscation in quasi-polynomial
time.

The main theorem does not need this file. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
namespace Pke.GeneralProof
open Filter Pke.Keys Pke.IndependentFactors Unif Pke.WeakPrfs.Lin Pke.Schemes

/-- Families of schemes and obfuscators can be restricted to fewer indices. -/
theorem objects_of_fewer_indices {ι : Type} {Ok Ok' : ι → Prop} {args : ι → List ℕ} {a₀ : ℕ} {n m : ι → ℕ}
    {H : ι → ℕ → Prop} (h : Generic.Objects Ok args a₀ n m H) (sub : ∀ i, Ok' i → Ok i) :
    Generic.Objects Ok' args a₀ n m H := by
  have run {ι : Type} {Ok Ok' : ι → Prop} {args n a b f} (sub : ∀ i, Ok' i → Ok i)
      (h : Generic.Runs Ok args n (a := a) (b := b) f) :
      Generic.Runs Ok' args n f := h.imp fun M => Exists.imp fun c r i ok => r i (sub i ok)
  exact ⟨h.1.imp fun S d => ⟨run sub d.1, run sub d.2.1, run sub d.2.2.1, fun i ok => d.2.2.2 i (sub i ok)⟩,
    h.2.imp fun O k => ⟨run (fun q ok => ⟨sub _ ok.1, ok.2⟩) k.1, run (fun q ok => ⟨sub _ ok.1, ok.2⟩) k.2.1,
      fun q ok => k.2.2 q ⟨sub _ ok.1, ok.2⟩⟩⟩

/-- The setting (W, j) and the scale m for the dimension 2^x. Here W = m = x, and ω = 2^j is about x³. -/
def settingForDimension (x : ℕ) : ℕ × ℕ × ℕ := (x, 3 * (x.log2 + 1), x)

/-- In this setting ω lies between x³ and x⁴, so the exponent U² m of the running time is polynomial in x. -/
theorem settingForDimension_bounds {x : ℕ} (hx : 8 ≤ x) (κ : ℕ) :
    x ^ 3 ≤ 2 ^ (3 * (x.log2 + 1)) ∧ 2 ^ (3 * (x.log2 + 1)) ≤ x ^ 4 ∧
    Generic.U κ (3 * (x.log2 + 1)) ^ 2 * x ≤ x ^ (8 * Generic.E κ + 1) := by
  have a : 2 ^ (3 * (x.log2 + 1)) ≤ x ^ 4 := by
    have := Nat.log2_self_le (show x ≠ 0 by omega)
    rw [pow_mul', pow_succ x 3]
    refine (Nat.pow_le_pow_left (show _ ≤ x * 2 by rw [pow_succ]; omega) 3).trans ?_
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ hx
  refine ⟨by rw [pow_mul']; exact Nat.pow_le_pow_left Nat.lt_log2_self.le 3, a, ?_⟩
  rw [pow_succ x]
  refine Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (Nat.pow_le_pow_left a _) 2).trans_eq ?_)
  rw [← pow_mul, ← pow_mul]
  congr 1
  omega

/-- For large x, this choice meets the conditions of the general construction. -/
theorem settingForDimension_admissible (c₀ : ℕ) : ∃ x₀ ≥ 8, ∀ x ≥ x₀, Ok c₀ (settingForDimension x) := by
  have ev : ∀ᶠ x : ℕ in atTop, c₀ ^ 2 * (3 * (x + 1) + 2) + 4 * c₀ ^ 2 * (x + 12) ^ 2 ≤ x ^ 3 := by growth
  obtain ⟨x₀, ev⟩ := eventually_atTop.1 ev
  refine ⟨x₀ + c₀ + 8, by omega, fun x hx => ?_⟩
  have a := (ev x (by omega)).trans (settingForDimension_bounds (by omega) 0).1
  have := Nat.log2_le_self x
  exact ⟨⟨show 0 < x by omega, Nat.succ_pos _,
    le_trans (Nat.mul_le_mul_left _ (show 3 * (x.log2 + 1) + 2 ≤ 3 * (x + 1) + 2 by omega))
      ((Nat.le_add_right ..).trans a), (Nat.le_add_left ..).trans a⟩, show c₀ ≤ x by omega⟩

/-- Put A = a + B + 6. Then LPN with 2^(x^A) samples and A β + x^A bits of security gives the hypothesis at both scales,
with all the security that the general construction needs for β bits of its own. The rate is r/(s + 1). -/
theorem constant_rate_gives_both_scales (I : LpnTranslatesAndWeakens) (Li : LowRankPlusSparseGivesPads)
    (Wa : AnyRateGivesLowRankPlusSparse) (Vo : MajorityErrorBounds) (Pa : LpnGivesShallowWeakPrf)
    (Hi : LpnGivesHardHint) {c₀ B : ℕ} (large : Generic.Large Sig.ka c₀) (hB : B = 8 * Generic.E Sig.ka + 1) (a d : ℕ) :
    ∃ x₀, ∀ x ≥ x₀, ∀ β ≤ 2 ^ x, ∀ r s, 2 * r ≤ s → (s + 1) ^ 2 ≤ x * (s + 1 - 2 * r) ^ 2 →
      LpnHardAt (2 ^ x) (2 ^ x ^ (a + B + 6)) r s ((a + B + 6) * β + x ^ (a + B + 6)) →
      Both (settingForDimension x) (a * (β + d * x ^ B + top (settingForDimension x))) := by
  obtain ⟨x₀, -, ok⟩ := settingForDimension_admissible c₀
  obtain ⟨x₁, scale⟩ := constant_rate_gives_hypothesis I Li Wa Vo Pa Hi (B + 4)
  have ev : ∀ᶠ x : ℕ in atTop, a + x ^ (B + 4 + 1) ≤ 2 ^ x := by growth
  obtain ⟨x₂, ev⟩ := eventually_atTop.1 ev
  refine ⟨x₀ + x₁ + x₂ + a * (d + 1) + 8, fun x hx β hβ r s half bias hard => ?_⟩
  have up {i j : ℕ} (h : i ≤ j) : x ^ i ≤ x ^ j := Nat.pow_le_pow_right (by omega) h
  obtain ⟨lo, hi, tp⟩ := settingForDimension_bounds (x := x) (by omega) Sig.ka
  rw [← hB] at tp
  replace ev := ev x (by omega)
  -- The security L that is needed is at most 2^(2x), and LPN has enough for L and the loss of the reduction.
  have level : a * (β + d * x ^ B + top (settingForDimension x)) ≤ a * β + x ^ (B + 4 + 1) :=
    calc _ ≤ a * (β + d * x ^ B + x ^ B) := Nat.mul_le_mul_left _ (Nat.add_le_add_left tp _)
      _ = a * β + x ^ B * (a * (d + 1)) := by generalize x ^ B = y; ring
      _ ≤ _ := Nat.add_le_add_left ((Nat.mul_le_mul_left _ (by omega)).trans (up (show B + 1 ≤ _ by omega))) _
  generalize a * (β + d * x ^ B + top (settingForDimension x)) = L at *
  have l₁ : L ≤ 2 ^ (2 * x) := by
    have p := Nat.mul_le_mul_left a hβ
    have q : x ^ (B + 4 + 1) ≤ x ^ (B + 4 + 1) * 2 ^ x := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos x)
    rw [two_mul, pow_add]
    exact le_trans (by rw [add_mul]; omega) (Nat.mul_le_mul_right _ ev)
  have l₂ : L + x ^ (B + 4 + 1) ≤ (a + B + 6) * β + x ^ (a + B + 6) := by
    have p := Nat.mul_le_mul_right β (show a ≤ a + B + 6 by omega)
    have q := (Nat.mul_le_mul_left (x ^ (B + 4 + 1)) (show 2 ≤ x by omega)).trans
      (up (show B + 4 + 1 + 1 ≤ a + B + 6 by omega))
    omega
  -- So the hypothesis holds at every scale z ≥ x with U z ≤ x^B, and in particular at x and at U x.
  have Up : 0 < Generic.U Sig.ka (3 * (x.log2 + 1)) := Nat.pow_pos (Nat.two_pow_pos _)
  have one (z) (xz : x ≤ z) (hz : Generic.U Sig.ka (3 * (x.log2 + 1)) * z ≤ x ^ B) :=
    scale x (by omega) _ c₀ _ z r s L _ large (ok x (by omega)).1 lo xz
    (hz.trans (up (by omega)))
      ((Nat.mul_le_mul hi ((Nat.le_mul_of_pos_left _ Up).trans hz)).trans ((mul_comm ..).trans (pow_add ..).symm).le)
    half bias l₁ l₂ (I.2 _ _ _ _ _ _ _ (Nat.pow_le_pow_right two_pos (up (by omega))) le_rfl hard)
  rw [sq, mul_assoc] at tp
  exact ⟨one x le_rfl ((Nat.le_mul_of_pos_left _ Up).trans tp), one _ (Nat.le_mul_of_pos_left _ Up) tp⟩

/-- Let u be the logarithm of the security parameter, and x about its A-th root. Then encryption with k ≤ u^(a'/b') bits
of security calls for at most x^A' bits from LPN, and stays below the limit 2^x of the construction. -/
theorem security_needed_for_encryption_le (A A' a' b' c : ℕ) (hA : A < A') (A0 : 0 < A) (lt : a' * A < A' * b') :
    ∃ x₀, ∀ x ≥ x₀, ∀ u k, u < (x + 1) ^ A → k ^ b' ≤ u ^ a' →
    A * (k + c * u) + x ^ A ≤ x ^ A' ∧ k + c * u ≤ 2 ^ x := by
  have ev : ∀ᶠ x : ℕ in atTop, x ^ A' ≤ 2 ^ x := by growth
  obtain ⟨x₀, ev⟩ := eventually_atTop.1 ev
  refine ⟨x₀ + (3 * A) ^ b' * 2 ^ (A * a') + 3 * A * c * 2 ^ A + 3, fun x hx u k hu hk => ?_⟩
  have up {i j : ℕ} (h : i ≤ j) : x ^ i ≤ x ^ j := Nat.pow_le_pow_right (by omega) h
  replace hu : u ≤ (2 * x) ^ A := hu.le.trans (Nat.pow_le_pow_left (by omega) A)
  -- Each of the three terms is at most a third of x^A'.
  have p₁ : 3 * A * k ≤ x ^ A' := by
    refine (Nat.pow_le_pow_iff_left (n := b') (by rintro rfl; omega)).1 ?_
    rw [mul_pow, ← pow_mul]
    refine (Nat.mul_le_mul_left _ (hk.trans (Nat.pow_le_pow_left hu a'))).trans ?_
    rw [← pow_mul, mul_pow 2, ← mul_assoc]
    refine (Nat.mul_le_mul_right _ (show _ ≤ x by omega)).trans ?_
    rw [← pow_succ']
    exact up (by rw [mul_comm A]; omega)
  have p₂ : 3 * A * c * u ≤ x ^ A' := by
    refine (Nat.mul_le_mul_left _ hu).trans ?_
    rw [mul_pow, ← mul_assoc]
    exact (Nat.mul_le_mul_right _ (show _ ≤ x by omega)).trans ((pow_succ' ..).ge.trans (up hA))
  have p₃ : 3 * x ^ A ≤ x ^ A' := (Nat.mul_le_mul_right _ (show _ ≤ x by omega)).trans ((pow_succ' ..).ge.trans (up hA))
  have e : 3 * (A * (k + c * u)) = 3 * A * k + 3 * A * c * u := by ring
  have := ev x (by omega)
  have : k + c * u ≤ A * (k + c * u) := Nat.le_mul_of_pos_left _ A0
  omega

/-- Run the general construction in the setting `settingForDimension`. For encryption with security parameter t, take x
to be about the A-th root of log t, which makes the time polynomial. For obfuscation, use
`slowObfuscation_of_family`. -/
theorem constant_rate_of_steps (En : GeneralSchemesExist) (Ou : FamiliesRunOnMachines) (Al : OneSchemeAlongIndices)
    (I : LpnTranslatesAndWeakens) (Li : LowRankPlusSparseGivesPads) (Wa : AnyRateGivesLowRankPlusSparse)
    (Vo : MajorityErrorBounds) (Pa : LpnGivesShallowWeakPrf) (Hi : LpnGivesHardHint) : StandardLpn.ConstantRate := by
  obtain ⟨c₀, a, large, enc, obf⟩ := En
  -- The setting for x can be computed in time 2^O(x^B).
  obtain ⟨B, hB⟩ : ∃ B, B = 8 * Generic.E Sig.ka + 1 := ⟨_, rfl⟩
  have both := constant_rate_gives_both_scales I Li Wa Vo Pa Hi large hB a
  obtain ⟨x₀, eight, ok⟩ := settingForDimension_admissible c₀
  have self (x : ℕ) : x ≤ x ^ B := Nat.le_self_pow (by omega) x
  have tree : PTree (inp (x₀ ≤ ·) (fun x => [x]) (· ^ B)) fun x =>
      inp (Ok c₀) args top ⟨settingForDimension x.1, ok x.1 x.2⟩ := by
    have hx : PTime (inp (x₀ ≤ ·) (fun x => [x]) (· ^ B)) fun x => x.1 := PTree.self.fst.fst
    have two : PTime (inp (x₀ ≤ ·) (fun x => [x]) (· ^ B)) fun x => 2 ^ x.1 ^ B := PTree.self.snd
    have hj := (PTime.const 3).mulNat (hx.log2.addNat (.const 1))
    have hω := (PTime.const 2).powNat hj
      ((hx.powConst 4).pbound.of_le fun x => (settingForDimension_bounds (eight.trans x.2) 0).2.1)
    have ht : PTime (inp (x₀ ≤ ·) (fun x => [x]) (· ^ B)) fun x => top (settingForDimension x.1) :=
      ((hω.powConst (Generic.E Sig.ka)).powConst 2).mulNat hx
    exact (hx.cons (hj.cons (hx.cons .nil))).pair
      ((PTime.const 2).powNat ht
         (two.pbound.two_pow_of_le fun x => hB ▸ (settingForDimension_bounds (eight.trans x.2) Sig.ka).2.2))
  -- So the general construction gives schemes and obfuscators that are indexed by x and run on machines.
  replace enc := enc.pull (m' := fun x => x.1) _ tree (fun _ => rfl) fun _ _ h => h
  replace obf := obf.pull (m' := fun x => x.1) _ tree (fun _ => rfl) fun _ _ h => h
  obtain ⟨a₀, d, obj⟩ := Ou ℕ (x₀ ≤ ·) (fun x => [x]) (· ^ B) id
    (fun x β => Both (settingForDimension x) (a * (β + top (settingForDimension x)))) 1
    (fun x hx => ⟨Nat.pow_pos (by omega), self x, rfl,
       fun y hy => List.mem_singleton.1 hy ▸ (self x).trans Nat.lt_two_pow_self.le⟩) enc obf
  obtain ⟨x₁, one⟩ := both d
  obtain ⟨A, hA⟩ : ∃ A, a + B + 6 = A := ⟨_, rfl⟩
  rw [hA] at both one
  refine ⟨A, B, x₀ + x₁, a₀, by omega, by omega,
    objects_mono (objects_of_fewer_indices obj fun x hx => (Nat.le_add_right ..).trans hx)
      fun x β hx ⟨hβ, r, s, half, bias, hard⟩ => ?_,
    fun r s half => And.symm ⟨fun ρ ρ0 ⟨N, hard⟩ => ?_, fun A' a' b' hA' lt ⟨N, hard⟩ => ?_⟩⟩
  -- They are secure under LPN, since a bias of x^(-1/4) is more than enough.
  · obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    refine one x ((Nat.le_add_left ..).trans hx) β hβ r s (by omega) ((Nat.pow_le_pow_iff_left two_ne_zero).1 ?_)
      (I.1 _ _ _ _ _ hard)
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (x ^ 2)]
    exact bias.trans (Nat.mul_le_mul_left _ (Nat.le_self_pow two_ne_zero x))
  -- Subexponential hardness gives obfuscation.
  · obtain ⟨N₁, lev⟩ := security_loss_le_subexponential A ρ ρ0
    obtain ⟨x₂, two⟩ := both 0
    have low (x : ℕ) : 2 ^ (x / (2 * ρ)) ≤ 2 ^ x := Nat.pow_le_pow_right two_pos (Nat.div_le_self ..)
    refine ⟨⟨N + N₁ + s ^ 4,
      fun x hx => ⟨low x, r, s, half, le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))),
      lpn_hard_mono (hard x (by omega)) (lev x (by omega))⟩⟩,
      slowObfuscation_of_family (N := N + N₁ + x₂ + s ^ 2)
        (H := fun x β => Both (settingForDimension x) (a * (β + top (settingForDimension x))))
        (by omega) (by omega) ρ0 obf fun x hx => ?_⟩
    obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    have := two x (by omega) _ (low x) r s (by omega)
      (le_trans (by omega) (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))))
      (I.1 _ _ _ _ _ (lpn_hard_mono (hard x (by omega)) (lev x (by omega))))
    rwa [zero_mul, add_zero] at this
  -- Quasi-polynomial hardness gives encryption. With x about the A-th root of log t, the time is polynomial in t.
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  obtain ⟨A, rfl⟩ : ∃ A₁, A = A₁ + 1 := ⟨A - 1, by omega⟩
  have root (y u : ℕ) : y ≤ Nat.nthRoot (A + 1) u ↔ y ^ (A + 1) ≤ u := Nat.le_nthRoot_iff A.succ_ne_zero
  have hx : PTime (Coded.enc : ℕ → Unif.Tree) fun t => max x₀ (Nat.nthRoot (A + 1) t.log2) :=
    (PTime.const x₀).maxNat (PTime.self.log2.nthRoot _)
  obtain ⟨S, c, t₀, key, en, de, cca⟩ := Al _ _ _ _ (fun t => ⟨max x₀ (Nat.nthRoot (A + 1) t.log2), le_max_left ..⟩) enc
    ((hx.cons .nil).pair ((PTime.const 2).powNat (hx.powConst B)
        ((PTime.self.pbound.add (.const (2 ^ x₀ ^ B))).of_le fun t => by
      rcases le_total (Nat.nthRoot (A + 1) t.log2) x₀ with h | h
      · rw [max_eq_left h]; exact Nat.le_add_left ..
      · have p := (root _ t.log2).1 le_rfl
        have q := Nat.pow_le_pow_right (show 0 < Nat.nthRoot (A + 1) t.log2 by omega) (show B ≤ A + 1 by omega)
        have := self (Nat.nthRoot (A + 1) t.log2)
        have := Nat.log2_le_self t
        rw [max_eq_right h]
        exact le_add_right ((Nat.pow_le_pow_right two_pos (q.trans p)).trans (Nat.log2_self_le (by omega))))))
  -- For large t, LPN in dimension 2^x has all the security that this scheme needs.
  obtain ⟨x₂, two⟩ := both 0
  obtain ⟨x₃, nums⟩ := security_needed_for_encryption_le _ A' a' b' c hA' A.succ_pos lt
  refine ⟨S, t₀ + 2 ^ (x₀ + x₂ + x₃ + N + (s + 1) ^ 2) ^ (A + 1), key, en, de, fun t ht k hk => ?_⟩
  have tp : t ≠ 0 := ((Nat.two_pow_pos _).trans_le ((Nat.le_add_left ..).trans ht)).ne'
  have big := (root _ _).2 ((Nat.le_log2 tp).2 ((Nat.le_add_left ..).trans ht))
  have next := not_le.1 (mt (root _ t.log2).2 (Nat.not_succ_le_self _))
  replace cca := cca t ((Nat.le_add_right ..).trans ht) k
  clear ht
  dsimp only at cca
  rw [max_eq_right (by omega)] at cca
  generalize Nat.nthRoot (A + 1) t.log2 = x at *
  obtain ⟨n₁, n₂⟩ := nums x (by omega) _ k next hk
  have := two x (by omega) _ n₂ r s (by omega)
    (le_trans (by omega) (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))))
    (I.2 _ _ _ _ _ _ _ le_rfl n₁ (I.1 _ _ _ _ _ (hard x (by omega))))
  rw [zero_mul, add_zero] at this
  exact cca ((Nat.le_add_right ..).trans n₂) this

end Pke.GeneralProof
