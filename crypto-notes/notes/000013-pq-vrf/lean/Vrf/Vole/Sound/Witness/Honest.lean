import Vrf.Vole.Sound.Witness.Real
import Vrf.Vole.Proof.CompleteHashed
import Vrf.Vole.Proof.CompleteFigures
/-! # At the same instance honest proofs are accepted, so soundness does not come from refusing -/
noncomputable section
namespace Vrf.Vole.Real
open Classical Common Gadget Fintype

theorem valid_eq (G : Gadget) (z : Sizes) {b : ℕ} (h : card G.Chal = 2 ^ b) (n : z.num ≤ z.den) :
    valid G z (fun _ => True) = z.num / z.den * ((2 ^ b - 1) / 2 ^ b) := by
  have : Nat.card {c : G.Chal // c ≠ 0 ∧ True} = 2 ^ b - 1 := by
    rw [← h, Nat.card_eq_fintype_card]
    simp only [and_true]
    convert Fintype.card_subtype_compl (· = (0 : G.Chal))
    simp
  rw [valid, this, Nat.card_eq_fintype_card, h, min_eq_left n, Nat.cast_sub Nat.one_le_two_pow]; norm_num
/-- With the counter test of lean.py the prover gives up with chance at most (q + 1)/2^1300. -/
theorem complete_at (F : LeanForm) (b d : ℕ) (a) (x : F.G.Exact) (gr : F.R.Graded (F.dm + 1)) (h : card F.G.Chal = 2 ^ b)
    (hb : 109 ≤ b) (hb' : b ≤ 128) (hd : 0 < d) (hd' : d ≤ 9) (num : F.z.num = 2 ^ (b - 64) / d) (den : F.z.den = 2 ^ 64)
    (ctr : F.z.counters = 2 ^ 32) : (F.system (Outer.fixed (S := F.S) F.R a)).Complete Pt.law fun q => (q + 1) / 2 ^ 1300 := by
  intro G RG E B q c
  refine (leanComplete _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Outer.fixed (S := F.S) _ a) _ _ _ x gr (.inl rfl)
    (fun _ _ k _ hy => by obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; exact k)
    (fixed_carries (S := F.S) _) G RG E B q c).trans ?_
  have n : F.z.num ≤ F.z.den := by
    rw [num, den]; exact (Nat.div_le_self ..).trans (Nat.pow_le_pow_right two_pos (by omega))
  have s := (stallFigures b d hb hb' hd hd').1
  rw [← ctr, ← num, show (2 : ℝ) ^ 64 = F.z.den by rw [den]; norm_num, ← valid_eq F.G F.z h n] at s
  have p : valid F.G F.z (fun _ => True) ≤ 1 := by
    rw [valid_eq F.G F.z h n]
    exact mul_le_one₀ (div_le_one_of_le₀ (by exact_mod_cast n) (by positivity))
      (div_nonneg (sub_nonneg.2 (one_le_pow₀ one_le_two)) (by positivity)) (div_le_one_of_le₀ (by simp) (by positivity))
  exact (mul_le_mul (by exact_mod_cast min_le_left ..) s (pow_nonneg (sub_nonneg.2 p) _) (by positivity)).trans_eq (mul_one_div ..)
theorem lean_complete (c : ℕ) :
    ((lean c).system (Outer.fixed (S := (lean c).S) _ (say _))).Complete Pt.law fun q => (q + 1) / 2 ^ 1300 :=
  complete_at (lean c) 112 9 _ Crt.exact_9_112 (graded _) (lean_page c).bits (by norm_num) (by norm_num) (by norm_num) le_rfl
    rfl rfl rfl
end Vrf.Vole.Real
