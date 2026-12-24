import Vrf.Vole.Sound.Proof.Flat
import Vrf.Nizk.Proof.Counts
import Vrf.Vole.Count.Proof.Numbers
/-! # The page's numbers follow from the claims with free parameters -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Fintype
set_option exponentiation.threshold 512

theorem cast_d (F : Form) : (F.d : ℝ) = max 2 (F.dm + 1 : ℝ) := by simp [Form.d]
theorem den_pos (z : Sizes) : (0 : ℝ) < z.den := Nat.cast_pos.2 (Nat.pos_of_neZero _)
variable {S : Shape} {z : Sizes} {b g : ℕ}
theorem roundErr_one (hK : card S.K = 2 ^ 128) (hl : S.ln = 4) (hb : card S.Chal = 2 ^ b) (hg : z.num * 2 ^ g ≤ z.den) :
    roundErr S z (card S.Chal) (2 ^ (-128 : ℤ)) ≤
      max ((2 : ℝ) ^ (3 * b - 512 : ℤ) / 6) (max ((2 : ℝ) ^ (-128 : ℤ)) (max 2 (S.dm + 1 : ℝ) / 2 ^ (b + g))) := by
  have e : (1 : ℝ) / 2 ^ 128 = 2 ^ (-128 : ℤ) := by rw [zpow_neg, one_div]; rfl
  unfold roundErr
  rw [hK, hl, hb]; push_cast
  refine max_le (max_le (le_max_of_le_left (le_of_eq ?_)) (le_max_of_le_right (le_max_left ..)))
    (le_max_of_le_right (max_le_max (by rw [← e]; norm_num) ?_))
  · rw [zpow_sub₀ two_ne_zero, show (3 * b : ℤ) = (b * 3 : ℕ) by push_cast; ring, zpow_natCast, pow_mul]
    norm_num; ring
  · have : (z.num : ℝ) / z.den ≤ 1 / 2 ^ g := by
      rw [div_le_div_iff₀ (den_pos z) (by positivity), one_mul]; exact_mod_cast hg
    calc _ ≤ max 2 (S.dm + 1 : ℝ) / 2 ^ b * (1 / 2 ^ g) := by gcongr
      _ = _ := by rw [pow_add]; field_simp
theorem roundErr_two {n : ℝ} (hK : card S.K = 2 ^ 128) (hl : S.ln = 4) (hb : card S.Chal = 2 ^ b)
    (hg : max 2 (S.dm + 1) * z.num * 2 ^ 128 ≤ 2 ^ b * z.den) (hn : n ^ 3 * 2 ^ (-512 : ℤ) / 6 ≤ 2 ^ (-128 : ℤ)) :
    roundErr S z n (2 ^ (-128 : ℤ)) ≤ 1 / 2 ^ 128 := by
  have e : (1 : ℝ) / 2 ^ 128 = 2 ^ (-128 : ℤ) := by rw [zpow_neg, one_div]; rfl
  unfold roundErr
  rw [hK, hl, hb]; push_cast
  refine max_le (max_le ?_ e.ge) (max_le (by norm_num) ?_)
  · refine le_trans (le_of_eq ?_) (hn.trans e.ge)
    norm_num; ring
  · have h : max 2 (S.dm + 1 : ℝ) * z.num * 2 ^ 128 ≤ 2 ^ b * z.den := by exact_mod_cast hg
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by positivity) (den_pos z)) (by positivity), one_mul]
    exact h
theorem boundOne_eq {d : ℕ} (hb : b ≤ 128) (hd : d * 2 ^ 128 ≤ 2 ^ (b + g)) (N : ℝ) :
    boundOne b g d N = N / 2 ^ 128 + 7 * N ^ 2 / 2 ^ 256 := by
  have e : (2 : ℝ) ^ (-128 : ℤ) = 1 / 2 ^ 128 := by rw [zpow_neg, one_div]; rfl
  have h1 : (d : ℝ) / 2 ^ (b + g) ≤ 2 ^ (-128 : ℤ) := by
    rw [e, div_le_div_iff₀ (by positivity) (by positivity), one_mul]; exact_mod_cast hd
  have h2 : (2 : ℝ) ^ (3 * b - 512 : ℤ) / 6 ≤ 2 ^ (-128 : ℤ) :=
    (div_le_self (by positivity) (by norm_num)).trans (zpow_le_zpow_right₀ one_le_two (by omega))
  rw [boundOne, max_eq_left h1, max_eq_right h2, e, mul_one_div]
theorem room_cast {n : ℕ} (h : 2 ^ 256 ≤ n) : (2 ^ 256 : ℝ) ≤ n := by exact_mod_cast h

theorem wholeAt (H : WholeExtracts) : WholeAt := fun F b g P hg hs hc gr bo => by
  intro e
  have main : ∀ (St W K : Type) (U : Outer (S := F.S) F.R St W K) (D : F.R.Doom (2 ^ (-128 : ℤ))), U.Reads D → U.Carries →
      (F.system U).Extracts Pt.law e := fun St W K U D r c G α RG E X q n m f => by
    refine (H F St W K U _ (2 ^ 256) D P.inj gr bo r c (by positivity) hs (room_cast P.digest) (room_cast hc)
      G α RG E X q n m f).trans (add_le_add ?_ le_rfl)
    rw [cast_d]
    exact mul_le_mul_of_nonneg_left (roundErr_one (S := F.S) P.field P.lines P.bits hg) (by positivity)
  exact ⟨main, fun h a => main _ _ _ _ _ (fixed_reads (S := F.S) h a _) (fixed_carries (S := F.S) a), fun h h' N _ => boundOne_eq h h' N⟩
theorem leanLongAt (H : LeanExtracts) : LeanLongAt := fun F b g P hg hs hc gr bo => by
  intro e
  have main : ∀ (St W K : Type) (U : Outer (S := F.S) F.R St W K) (D : F.R.Doom (2 ^ (-128 : ℤ))), U.Reads D → U.Carries →
      (F.system U).Extracts Pt.law e := fun St W K U D r c G α RG E X q n m f => by
    refine (H F St W K U _ (2 ^ 256) D P.inj gr bo r c (by positivity) hs (room_cast P.digest) (room_cast hc)
      G α RG E X q n m f).trans (add_le_add ?_ le_rfl)
    rw [cast_d]
    exact mul_le_mul_of_nonneg_left (roundErr_one (S := F.S) P.field P.lines P.bits hg) (by positivity)
  refine ⟨main, fun h a => main _ _ _ _ _ (fixed_reads (S := F.S) h a _) (fixed_carries (S := F.S) a),
    fun hb gd St W K U D r c G α RG E X q n m f => ?_⟩
  refine (H F St W K U _ (2 ^ 256) D P.inj gr bo r c (by positivity) hs (room_cast P.digest) (room_cast hc)
    G α RG E X q n m f).trans (add_le_add ?_ le_rfl)
  rw [div_eq_mul_one_div _ (2 ^ 128 : ℝ)]
  refine mul_le_mul_of_nonneg_left (roundErr_two (S := F.S) P.field P.lines P.bits gd ?_) (by positivity)
  rw [P.bits]; push_cast
  calc _ ≤ ((2 : ℝ) ^ 128) ^ 3 * 2 ^ (-512 : ℤ) / 6 := by gcongr; norm_num
    _ ≤ _ := by norm_num

theorem margin_of_cap {L C x : ℝ} (h : Count.Cap L C x) : Margin L C x := by
  have e' : (2 : ℝ) ^ (-268 : ℝ) = 2 ^ (-268 : ℤ) := by rw [← Real.rpow_intCast]; norm_num
  unfold Margin; rw [e']; exact h
theorem sets_small : ∀ y ∈ Count.sets, 17 ≤ y.2.2 ∧ y.2.1 / y.1 < 64 := by decide +kernel
/-- At each listed set, Lemma 2 applies and the points are few enough. -/
theorem LeanForm.Shaped.margin {F : LeanForm} {y} (hy : y ∈ Count.sets) (h : F.Shaped y) : ∃ x : Fin F.G.τ → ℕ, 2 ^ 136 ≤ card F.Com ∧
    F.G.τ ≤ 32 ∧ (∀ i, F.G.n i < 64) ∧ (∀ i, Margin (2 ^ (F.G.n i + 1)) (card F.Com) (x i)) ∧
    (∏ i, (2 ^ (F.G.n i + 1) + 2 * x i : ℝ)) ^ 3 * 2 ^ (-512 : ℤ) / 6 ≤ 2 ^ (-128 : ℤ) := by
  obtain ⟨hτ, hc, hn⟩ := h
  obtain ⟨τ, b', c⟩ := y
  obtain ⟨h32, cap, pts⟩ := Count.numbers.1 _ hy
  obtain ⟨h17, h64⟩ := sets_small _ hy
  dsimp only at *
  subst hτ
  have hd : ∀ i, F.G.n i + 1 = Count.depth F.G.τ b' i := hn
  refine ⟨fun i => Count.least (F.G.n i + 1) c, hc ▸ Nat.pow_le_pow_right two_pos (by omega), h32,
    fun i => by have := hn i; split at this <;> omega, fun i => margin_of_cap (by beta_reduce; rw [hc, hd i]; exact_mod_cast cap i), ?_⟩
  simpa [Count.points, hd] using pts
theorem terms_two {N r : ℝ} (h0 : 0 ≤ N) (h : r ≤ 1 / 2 ^ 128) : N * (r + 1.02 / 2 ^ 134) ≤ 1.03 * N / 2 ^ 128 :=
  calc _ ≤ N * (1 / 2 ^ 128 + 1.02 / 2 ^ 134) := by gcongr
    _ ≤ N * (1.03 / 2 ^ 128) := by gcongr; norm_num
    _ = _ := by ring
theorem leanAt (H : LeanSound) : LeanAt := fun F b P hg hs hh gr => by
  have free : ∀ x : Fin F.G.τ → ℕ, 2 ^ 136 ≤ card F.Com → F.G.τ ≤ 32 → (∀ i, F.G.n i < 64) →
      (∀ i, Margin (2 ^ (F.G.n i + 1)) (card F.Com) (x i)) →
      (∏ i, (2 ^ (F.G.n i + 1) + 2 * x i : ℝ)) ^ 3 * 2 ^ (-512 : ℤ) / 6 ≤ 2 ^ (-128 : ℤ) → F.SoundAt := fun x hc hτ hn hm hp => by
    have main : ∀ (St W K : Type) (U : Outer (S := F.S) F.R St W K) (D : F.R.Doom (2 ^ (-128 : ℤ))), U.Dooms D → U.Carries →
        (F.system U).SimSound Pt.law (fun q n m => boundTwo (q + (n + m) * nv F.S F.R)) :=
      fun St W K U D r c G α RG E X q n m f => by
        refine (H F St W K U _ (2 ^ 256) D x P.inj gr r c hh hc hτ hn hm (by positivity) hs (room_cast P.digest) le_rfl
          G α RG E X q n m f).trans (add_le_add ?_ le_rfl)
        exact terms_two (by positivity) (roundErr_two (S := F.S) P.field P.lines P.bits hg hp)
    have one : ∀ (St W K : Type) (U : Outer (S := F.S) F.R St W K) (D : F.R.Doom (2 ^ (-128 : ℤ))), U.Dooms D → U.Carries →
        (F.system U).Sound Pt.law fun q => boundTwo (q + nv F.S F.R) := fun St W K U D r c => by
      simpa using (main St W K U D r c).sound fun _ => rfl
    exact ⟨fun St W K U D r c => ⟨main St W K U D r c, one St W K U D r c⟩,
      fun h bo a => ⟨main _ _ _ _ _ (fixed_dooms (S := F.S) h a _ bo) (fixed_carries (S := F.S) a),
        one _ _ _ _ _ (fixed_dooms (S := F.S) h a _ bo) (fixed_carries (S := F.S) a)⟩⟩
  exact ⟨free, fun y hy h => let ⟨x, a, b, c, d, e⟩ := h.margin hy; free x a b c d e⟩
theorem grinds : Grinds := fun F b hb hd hn => by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hb
  have := Nat.mul_div_le (2 ^ k) F.d
  unfold Form.Ground
  rw [hd, hn, Nat.add_sub_cancel_left, pow_add]
  calc _ ≤ 2 ^ k * 2 ^ 128 := by gcongr
    _ = _ := by ring
end Vrf.Vole
