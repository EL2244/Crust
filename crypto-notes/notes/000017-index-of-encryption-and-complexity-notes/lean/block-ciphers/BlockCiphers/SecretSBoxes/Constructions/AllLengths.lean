import BlockCiphers.SecretSBoxes.SampleSystems.AllLengths

/-! The choice of the parameters for a construction that gives hard sample systems. -/

open scoped Classical

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.SecretSBoxes
open Pke Pke.LookupMatrices Pke.WeakPrfs.Lin Filter Goldreich
open LargeSBoxes (SchemeAtAllLengths UnpredictableSums pw)

theorem en_up {K z z' M s : ℕ} (h : HardSampleSystemAt K z M s) (hz : z ≤ z') : HardSampleSystemAt K z' M s := by
  obtain ⟨Ky, X, T, J, I, i1, i2, i3, i4, i5, i6, i7, u, w, F, a, b⟩ := h
  have p := pw hz
  obtain ⟨m, hm, R, hR, r⟩ := a.rcv
  refine ⟨Ky, X, T, J, I, i1, i2, i3, i4, i5, i6, i7, u, w, F, ⟨a.cK.trans (pw p), a.cJ.trans p, a.cI.trans p, a.cu.trans hz, a.cw.trans p, a.cT.trans p,
    a.ne, a.circ.mono p, a.uni, a.val, fun k ι e => le_trans ?_ (a.gap k ι e), ⟨m, hm.trans p, R, hR.mono p, r⟩, fun j b => (a.form j b).mono hz p⟩, b⟩
  exact one_div_le_one_div_of_le (by exact_mod_cast Nat.two_pow_pos z) (by exact_mod_cast p)

theorem en_log (a e : ℕ) : ∃ K₀, ∀ K ≥ K₀, ∃ κ, K ≤ 2 ^ κ ∧ a * (κ + 1) ^ e ≤ K := by
  have ev : ∀ᶠ z : ℕ in atTop, a * (z + 2) ^ e ≤ 2 ^ z := by growth
  obtain ⟨N, ev⟩ := eventually_atTop.1 ev
  refine ⟨2 ^ N, fun K hK => ⟨K.log2 + 1, Nat.lt_log2_self.le, ?_⟩⟩
  have K0 : K ≠ 0 := by have := Nat.two_pow_pos N; omega
  exact (ev _ ((Nat.le_log2 K0).2 hK)).trans (Nat.log2_self_le K0)

theorem construction_allLengths
    (systems : ∀ d, 0 < d → ∃ C, ∀ K t ρ, 0 < K → 0 < t → C * K * t ^ d ≤ ρ ^ d → GivesEncryption (HardSampleSystems K t ρ))
    {P : ℕ → ℕ → ℕ → ℕ → Prop} {f : ℕ → ℕ} (m : GivesSampleSystems P f)
    (hf : ∀ K, 6 ≤ K → 0 < f K ∧ f K ≤ 4 * K) (d : ℕ) (hd : 0 < d) : ∃ K₀, ∀ K ≥ K₀, ∀ ρ, K ≤ ρ ^ d → GivesEncryption (AtAllLengths (P K) ρ) := by
  obtain ⟨c, m⟩ := m
  obtain ⟨C, h⟩ := systems (2 * d) (by omega)
  obtain ⟨K₀, lg⟩ := en_log ((C + 1) * 4 * (2 * (c + 1)) ^ (2 * d)) (2 * d)
  refine ⟨K₀ + 6, fun K hK ρ hρ => ?_⟩
  obtain ⟨κ, k1, k2⟩ := lg K (by omega)
  obtain ⟨f0, f4⟩ := hf K (by omega)
  obtain ⟨t, ht⟩ : ∃ t, t = (c + 1) * (κ + 1) := ⟨_, rfl⟩
  have t0 : 0 < t := ht ▸ Nat.mul_pos (by omega) (by omega)
  have sq : (C + 1) * (4 * K) * (2 * t) ^ (2 * d) ≤ ρ ^ (2 * d) :=
    calc _ = (C + 1) * 4 * (2 * (c + 1)) ^ (2 * d) * (κ + 1) ^ (2 * d) * K := by
          rw [ht, ← mul_assoc 2, mul_pow (2 * (c + 1))]; generalize (2 * (c + 1)) ^ (2 * d) = x; generalize (κ + 1) ^ (2 * d) = y; ring
      _ ≤ K * K := Nat.mul_le_mul_right _ k2
      _ ≤ ρ ^ d * ρ ^ d := Nat.mul_le_mul hρ hρ
      _ = _ := by rw [← pow_add, two_mul]
  have tρ : 2 * t ≤ ρ := en_root (d := 2 * d) (by omega) ((Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))).trans sq)
  obtain ⟨ρ, rfl⟩ : ∃ ρ', ρ = ρ' + 1 := ⟨ρ - 1, by omega⟩
  have fit : 2 ^ (2 * d) * (C * f K * t ^ (2 * d)) ≤ 2 ^ (2 * d) * ρ ^ (2 * d) :=
    calc _ = C * f K * (2 * t) ^ (2 * d) := by rw [mul_pow 2 t]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_succ C) f4)
      _ ≤ _ := sq
      _ ≤ (2 * ρ) ^ (2 * d) := Nat.pow_le_pow_left (by omega) _
      _ = _ := mul_pow ..
  obtain ⟨p1, p2⟩ := h (f K) t ρ f0 t0 (Nat.le_of_mul_le_mul_left fit (Nat.two_pow_pos _))
  have step {L L' : ℕ → ℕ → Prop} {N₁ : ℕ} (T : AtAllLengths (P K) (ρ + 1) L) (dn : ∀ u j j', j' ≤ j → L u j → L u j')
      (h : ∀ u ≥ N₁, ∀ j, L' u j → L u (j + c * (K + (ρ + 1)) * u)) : HardSampleSystems (f K) t ρ L' := by
    obtain ⟨N, T⟩ := T
    refine ⟨N + N₁ + 1, fun u hu j hj => ?_⟩
    obtain ⟨μ, hμ⟩ : ∃ μ, (ρ + 1) * u = μ + 1 := ⟨(ρ + 1) * u - 1, by have := Nat.mul_pos (show 0 < ρ + 1 by omega) (show 0 < u by omega); omega⟩
    have T := T u (by omega) (j + c * (K * u + μ)) (dn u _ _ (by
      rw [mul_assoc, Nat.add_mul K, hμ]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _) (h u (by omega) j hj))
    rw [hμ] at T
    rw [Nat.add_mul] at hμ
    have tu : t * u ≤ ρ * u := Nat.mul_le_mul_right _ (by omega)
    have e : c * ((κ + 1) * u) ≤ t * u := by rw [ht, mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
    have := m K κ u μ j (by omega) k1 (by omega) (by omega) T
    exact (en_up this e).mono (pw (by omega)) le_rfl
  refine ⟨fun T => p1 fun q => step (N₁ := 0) (T (q + c * (K + (ρ + 1)))) (fun _ _ _ a b => le_trans a b) fun u _ j hj => ?_, fun s hs T => ?_⟩
  · show _ ≤ _
    rw [Nat.add_mul q]
    exact Nat.add_le_add_right hj _
  · obtain ⟨N₁, h⟩ := AnyPredicate.en_sub (c * (K + (ρ + 1))) s hs
    exact p2 (2 * s) (by omega) (step T (fun _ _ _ a b => le_trans a b) h)

theorem GivesEncryption.of_imp {T T' : (ℕ → ℕ → Prop) → Prop} (i : ∀ L, T L → T' L) (h : GivesEncryption T') : GivesEncryption T :=
  ⟨fun t => h.1 fun j => i _ (t j), fun s hs t => h.2 s hs (i _ t)⟩

end BlockCiphers.SecretSBoxes
