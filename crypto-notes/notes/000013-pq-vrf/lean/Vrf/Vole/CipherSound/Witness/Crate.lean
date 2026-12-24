import Vrf.Vole.CipherSound.Main
import Vrf.Vole.Aes.Main
import Vrf.Symmetric.Ascon.Witness.Constraints
import Vrf.Symmetric.Proof.Plain
import Vrf.Symmetric.Keys.Proof.Binds
import Vrf.Symmetric.Keys.Proof.PlantInst
/-! # The premises of Theorem B hold at the crate's sets, and the bounds are below 1 -/
noncomputable section
namespace Vrf.Vole.Cipher.Witness
open Classical Common Select Fintype Vrf.Symmetric Vrf.Symmetric.AsconVrf

/-- Each set of the Ascon VRF meets all premises of SoundAt. -/
theorem crate_sound (In : Type) (u : Setting) (c : u.Crate) (w : u.Wired) : let P := params In u
    P.Sound ∧ max 2 (P.dm + 1) * P.thr * 2 ^ 64 ≤ card P.G.Chal ∧
    ∃ B ≤ (128.8 : ℝ), Aes.Holds P.G (2 ^ P.c) (2 ^ B) (2 ^ (-140 : ℝ)) := by
  obtain ⟨ok, ex, -, ch, -⟩ := sets In u c w
  obtain ⟨s, hs, hG, hb, hc⟩ := c
  have sub : (Set.range (params In u).quad).Subsingleton := by rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩; rfl
  have sh : ∀ s ∈ [(9, 112, 136), (14, 117, 152), (7, 109, 136)], 2 ^ 32 ≤ 2 ^ (s.2.1 - 64) / 9 ∧
      max 2 (8 + 1) * (2 ^ (s.2.1 - 64) / 9) * 2 ^ 64 ≤ 2 ^ s.2.1 ∧ 0 < s.2.1 / s.1 := by decide +kernel
  have shares : Aes.Shares u.G s.1 s.2.1 := hG ▸ ⟨rfl, fun i => Nat.sub_add_cancel (le_add_right (sh s hs).2.2)⟩
  have t := sh s hs
  rw [← hb, ← ch] at t
  refine ⟨⟨ok, ex.inj, (constraints In u.G.K).2.1, t.1, sub.finite, ?_⟩, t.2.1, ?_⟩
  · rcases (Set.ncard_le_one sub.finite).2 sub |> Nat.le_one_iff_eq_zero_or_eq_one.1 with e | e <;> simp [e]
  · change ∃ B ≤ _, Aes.Holds u.G (2 ^ u.c) _ _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> rw [hc]
    exacts [⟨_, by norm_num, Aes.crate.1 _ shares _ le_rfl⟩, ⟨_, by norm_num, Aes.crate.2.1 _ shares _ le_rfl⟩,
      ⟨_, by norm_num, Aes.crate.2.2 _ shares _ le_rfl⟩]
set_option exponentiation.threshold 400 in
/-- Such sets exist, and have false statements. -/
theorem crate_false : ∃ u : Setting, u.Crate ∧ u.Wired ∧ ∃ s, (failing (params Unit u).R rfl).False s () () := by
  obtain ⟨u, -, c, w⟩ := wired_exists (9, 112, 136) (by simp)
  obtain ⟨y, hy⟩ : ∃ y, ∀ k, fn k 0 ≠ y := by
    by_contra h
    push Not at h
    have := Nat.card_le_card_of_surjective (fn · 0) h
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Keys.card_selfKey, Keys.card_state] at this
    exact absurd ((Nat.pow_le_pow_iff_right one_lt_two).1 this) (by omega)
  have k := constraints Unit u.G.K
  let s : St Unit := ⟨0, (), y, Classical.arbitrary _, 0, ()⟩
  have f := (flatSound (params Unit u).S (rel Unit u.G.K) k.1 ((), fun _ _ => ()) k.2.2.1).1 s
  have n : ¬ ∃ x, (rel Unit u.G.K).Holds (s, (), fun _ _ => ()) x := fun ⟨x, h⟩ => hy _ ((k.2.2.2 s _ x).1 h).1.2.symm
  exact ⟨u, c, w, s, f n () () trivial⟩
/-- A name that forgets a part of the statement, which a further oracle gives back. -/
theorem names_exist (P : Params) (s₀ : P.St) : ∃ A : Names P fun _ : Unit => P.St, A.Ok ∧ ∀ s, A.name s = s₀ :=
  ⟨⟨fun _ => s₀, fun _ => call (R := Two (V P) fun _ : Unit => P.St) (.inr ()), 0⟩,
    ⟨fun _ _ => trivial, fun _ => ⟨le_rfl, fun _ => trivial⟩, Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, fun _ => rfl⟩
set_option exponentiation.threshold 3000 in
/-- At the work 2^120 the quantum bound of SoundAt is below 1/8, and at 2^120 calls the classical bound is below 2^-7. -/
theorem below_one : (2 : ℝ) ^ 120 / 2 ^ 139 + sharedBound (2 ^ 120) (1.00001 / 2 ^ 128) (2 ^ 256) 12 < 1 / 8 ∧
    1.03 * (2 : ℝ) ^ 120 / 2 ^ 128 + 19 * (2 ^ 120) ^ 2 / 2 ^ 256 < 1 / 2 ^ 7 := by
  refine ⟨?_, by norm_num⟩
  have a : √((2 : ℝ) ^ 120) = 2 ^ 60 := by rw [show (2 : ℝ) ^ 120 = (2 ^ 60) ^ 2 by norm_num]; exact Real.sqrt_sq (by positivity)
  have b : √((2 : ℝ) ^ 256) = 2 ^ 128 := by rw [show (2 : ℝ) ^ 256 = (2 ^ 128) ^ 2 by norm_num]; exact Real.sqrt_sq (by positivity)
  have c : √((1.00001 : ℝ) / 2 ^ 128) ≤ 1.00001 / 2 ^ 64 := Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
  have d : ∑ r ∈ Finset.Icc (2 : ℕ) (max 12 2), (r : ℝ) ^ 12 / r.factorial * ((4 * 2 ^ 120) ^ r / (2 ^ 256) ^ (r - 1)) ≤ 0.51 := by
    rw [show max 12 2 = 12 from rfl]
    simp only [Finset.sum_Icc_succ_top, Nat.reduceLeDiff, Finset.Icc_self, Finset.sum_singleton, Nat.factorial]; norm_num
  unfold sharedBound
  rw [a, b]
  calc _ ≤ (2 : ℝ) ^ 120 / 2 ^ 139 + (1 + (12 : ℕ) * 0.51) * 2 ^ 120 * (1.00001 / 2 ^ 64 + (12 : ℕ) * 2 ^ 60 / 2 ^ 128) ^ 2 := by gcongr
    _ < _ := by norm_num
/-- At 2^121 the quantum bound is above 1/2. -/
theorem above_half : 1 / 2 < sharedBound (2 ^ 121) (1 / 2 ^ 128) (2 ^ 256) 12 := by
  have a : (1.41 * 2 ^ 60 : ℝ) ≤ √(2 ^ 121) := Real.le_sqrt_of_sq_le (by norm_num)
  have b : √((1 : ℝ) / 2 ^ 128) = 1 / 2 ^ 64 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  have c : √((2 : ℝ) ^ 256) = 2 ^ 128 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  have d : (2 : ℝ) ^ 12 / 2 * ((4 * 2 ^ 121) ^ 2 / 2 ^ 256) ≤
      ∑ r ∈ Finset.Icc (2 : ℕ) (max 12 2), (r : ℝ) ^ 12 / r.factorial * ((4 * 2 ^ 121) ^ r / (2 ^ 256) ^ (r - 1)) :=
    le_trans (by norm_num [Nat.factorial]) (Finset.single_le_sum (f := fun r : ℕ => (r : ℝ) ^ 12 / r.factorial * ((4 * 2 ^ 121) ^ r / (2 ^ 256) ^ (r - 1)))
      (fun _ _ => by positivity) (show 2 ∈ Finset.Icc 2 (max 12 2) by decide))
  rw [sharedBound, b, c]
  generalize ∑ r ∈ Finset.Icc (2 : ℕ) (max 12 2), (_ : ℝ) = s at d
  have s0 : 0 ≤ s := le_trans (by positivity) d
  generalize √((2 : ℝ) ^ 121) = u at a
  calc _ < (1 + (12 : ℕ) * ((2 : ℝ) ^ 12 / 2 * ((4 * 2 ^ 121) ^ 2 / 2 ^ 256))) * 2 ^ 121 * (1 / 2 ^ 64 + (12 : ℕ) * (1.41 * 2 ^ 60) / 2 ^ 128) ^ 2 := by
        norm_num
    _ ≤ _ := by gcongr
end Vrf.Vole.Cipher.Witness
