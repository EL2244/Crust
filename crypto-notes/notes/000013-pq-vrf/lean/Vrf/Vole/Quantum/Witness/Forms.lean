import Vrf.Vole.Quantum.Main
import Vrf.Vole.Sound.Witness.Real
import Vrf.Vole.Sound.Witness.Broken
import Quantum.Lift.Proof.Mixture
/-! # The premises hold together at the page's sizes, and three broken proofs lose -/
noncomputable section
namespace Vrf.Vole.QWitness
open Classical Common Gadget Fintype Select Vrf.Math

/-! ## The slim proof at 9 trees, 112 bits and 17-byte commitments -/
abbrev F := Real.lean 136
def doom : F.R.Doom (2 ^ (-128 : ℤ)) := F.R.flatDoom rfl _
/-- Some statement is false, and the statement 1 is not. -/
theorem falsity : (∃ s, doom.False s () ()) ∧ ¬ doom.False (1 : Gf 128) () () := by
  refine ⟨?_, fun h => (h () fun _ => 1).elim (fun ⟨k, e⟩ => e (show (1 : Gf 128) ^ 2 - 1 = 0 by simp)) fun ⟨k, e⟩ => e (show (1 : Gf 128) ^ 9 - 1 = 0 by simp)⟩
  obtain ⟨s, h⟩ := Real.exists_false (W := Fin 128 ⊕ Fin 712) (.inl 0)
  exact ⟨s, fixed_dooms (S := F.S) (Real.flat _) (Real.say _) _ (Real.boolean _) s h () () trivial⟩
/-- With digests, and a bound below 2^-6 at the work 2^120. -/
theorem digests : (F.ops.QSound (.random Pt.law) doom fun q d h =>
      work F.S F.R q d h / 2 ^ 134 + chainBound (work F.S F.R q d h) (1 / 2 ^ 128) (2 ^ 256) 4) ∧
    (2 : ℝ) ^ 120 / 2 ^ 134 + chainBound (2 ^ 120) (1 / 2 ^ 128) (2 ^ 256) 4 ≤ 1 / 2 ^ 6 := by
  refine ⟨(leanQuantum.2.2 F 112 doom (Real.lean_page _) (grinds _ _ (by norm_num) rfl rfl) (card_fin _) (Real.graded _)
    (9, 112, 17) (by decide +kernel) ⟨rfl, Real.card_bits _, by decide⟩).2 (.inr Real.room), ?_⟩
  have a : √((2 : ℝ) ^ 120) = 2 ^ 60 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  have b : √((1 : ℝ) / 2 ^ 128) = 1 / 2 ^ 64 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  have c : √((2 : ℝ) ^ 256) = 2 ^ 128 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  rw [chainBound, a, b, c]; norm_num
abbrev Whole := Script (S := F.S) F.R Real.Long
instance : Fintype F.S.First := haveI : Fintype F.S.Fix := inferInstance; inferInstance
set_option synthInstance.maxSize 512 in
instance : Fintype Whole := inferInstanceAs (Fintype ((Gf 128 × Real.Long × F.S.First × Unit) ×
  Option ((Fin 4 → Gf 128) × (Fin 4 → Gf 128) × Unit) × (Fin 1 → Option Unit) × Option ((Fin 8 → Gf 128) × Gf 128)))
def script (σ : Real.Long) : Whole := (((0 : Gf 128), σ, (0, 0, 0), ()), none, fun _ => none, none)
instance : Nonempty Whole := ⟨script 0⟩
/-- The same proof, whose points hold whole transcripts. -/
@[reducible] def F' : LeanForm := { F with z := ⟨Real.Long, Unit, Whole, Unit, 2 ^ 32, 2 ^ 48 / 9, 2 ^ 64, false, false⟩, co := .derived (), sa := .hashed }
theorem running : (F'.running (.refl _)).QSound (.random Pt.law) doom fun q d h => work F.S F.R q d h / 2 ^ 128 := by
  have p := Real.lean_page 136
  refine (leanQuantum.2.2 F' 112 doom ⟨p.field, rfl, p.bits, ?_, p.inj⟩ (grinds _ _ (by norm_num) rfl rfl) (card_fin _) (Real.graded _)
    (9, 112, 17) (by decide +kernel) ⟨rfl, Real.card_bits _, by decide⟩).1 _
  exact (Real.card_bits 256).ge.trans (card_le_of_injective script fun _ _ e => congrArg (·.1.2.1) e)

/-- The work at 2^30 queries in 2^30 rounds gives less than 2^-65. -/
theorem work_at : work F.S F.R (2 ^ 30) (2 ^ 30) 0 / 2 ^ 128 ≤ 1 / 2 ^ 65 := by
  have a : √((0 : ℕ) + 2 * (213632 : ℕ) : ℝ) ≤ 2 ^ 10 := Real.sqrt_le_iff.2 (by norm_num)
  have b : √(((2 ^ 30 : ℕ) : ℝ) * (2 ^ 30 : ℕ)) = 2 ^ 30 := by rw [Real.sqrt_mul_self] <;> norm_num
  rw [work, Real.lean_nv, Core.work, b]
  calc _ ≤ ((2 : ℝ) ^ 10 + 2 * 2 ^ 30) ^ 2 / 2 ^ 128 := by gcongr
    _ ≤ _ := by norm_num
/-- One tree at ref.py's sizes: 121 bits, 9 further bits, degree 9, and a 128-bit salt with the statement in the first digest. -/
@[reducible] def W : Vole.Whole := { Real.whole with
  z := ⟨Bits (Fin 128), Bits (Fin 128), Real.Long, Unit, 2 ^ 32, 1, 2 ^ 9, false, true⟩, co := .fresh, sa := .bare (.refl _), cap := 106 }
theorem oneTree : W.ops.QSound (.random Pt.law) (W.R.flatDoom rfl (2 ^ (-128 : ℤ))) fun q d h =>
    work W.S W.R q d h / 2 ^ 129 + chainBound (work W.S W.R q d h) (9 / 2 ^ 130) (2 ^ 256) 4 := by
  refine ((wholeQuantumBits W 121 9 _ (Real.page (by decide) _ rfl rfl (Real.card_bits 256).ge) (by decide) (Real.graded _)).2
    (.inl rfl)).mono fun q d h => le_of_eq ?_
  have l : leafErr W.S = 1 / 2 ^ 129 := by simp [leafErr, ZMod.card]; norm_num
  rw [l, mul_one_div, show W.toForm.d = 9 from rfl]
  congr 2; norm_num

/-! ## A small instance and its broken forms -/
open Toy
variable {ln : ℕ} {Salt Com : Type} [Fintype Salt] [Nonempty Salt] [Fintype Com] [Inhabited Com]
theorem loses {s₀ pick tag b} (w : 1 - 1 / 2 ^ 20 ≤ (system ln Salt Com).sound (Nizk.rom .closed Pt.law) (Nizk.own (cheat s₀ pick tag)))
    (h : (Toy.F ln Salt Com).ops.QSound (.random Pt.law) (R.flatDoom rfl 0) b) : 1 - 1 / 2 ^ 20 ≤ b 0 0 71 :=
  w.trans ((toSystem _ _ _ _ _ _ _ _ _ _ _ _ _ _ b _ _ .closed Qrom.all _ 0 0 71
    (fixed_dooms (S := S ln Salt Com) (plain_flat _ _) say _ boolean) ((Quantum.Lifting.mixtures.1 _ _ _).1 _)
    ((Qrom.Counted.classical (cheat_calls s₀ pick tag)).mono (Nat.zero_le 1) le_rfl le_rfl le_rfl)).2 _ h)
/-- With no line, a salt of one value, or commitments of one value, no bound is below 1 - 2^-20 at 71 calls. -/
theorem broken (b : ℕ → ℕ → ℕ → ℝ) :
    ((Toy.F 0 Long Long).ops.QSound (.random Pt.law) (R.flatDoom rfl 0) b → 1 - 1 / 2 ^ 20 ≤ b 0 0 71) ∧
    ((Toy.F 4 Unit Long).ops.QSound (.random Pt.law) (R.flatDoom rfl 0) b → 1 - 1 / 2 ^ 20 ≤ b 0 0 71) ∧
    ((Toy.F 4 Long Unit).ops.QSound (.random Pt.law) (R.flatDoom rfl 0) b → 1 - 1 / 2 ^ 20 ≤ b 0 0 71) :=
  ⟨loses noLines, loses shortSalt, loses noCommitments⟩
/-- The unbroken instance has a bound below 2^-20 there. -/
theorem unbroken : ∃ b, (Toy.F 4 Long Long).ops.QSound (.random Pt.law) (R.flatDoom rfl 0) b ∧ b 0 0 71 ≤ 1 / 2 ^ 20 := by
  have c : (2 ^ 256 : ℝ) ≤ card Long := Real.room
  refine ⟨_, (leanQuantum.2.1 (Toy.F 4 Long Long) 0 _ iso.injective graded).2 _ (by positivity) (.inr c) c, ?_⟩
  have w : work (S 4 Long Long) R 0 0 71 = 615 := by
    rw [work, nv_eq, Core.work]; norm_num
  have r : roundErr (S 4 Long Long) (z Long) (card G.Chal) 0 ≤ 1 / 2 ^ 30 := by
    simp only [roundErr, card_K, card_Ch']; norm_num
  have l : leafErr (S 4 Long Long) = 1 / 2 ^ 129 := by simp [leafErr, ZMod.card]; norm_num
  have a : √(615 : ℝ) ≤ 25 := Real.sqrt_le_iff.2 (by norm_num)
  have b : √((1 : ℝ) / 2 ^ 30) = 1 / 2 ^ 15 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  have e : √((2 : ℝ) ^ 256) = 2 ^ 128 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  calc _ ≤ 615 * (1 / 2 ^ 129) + (1 + 8 * 615 ^ 2 / 2 ^ 256) ^ 4 * 615 * (√(1 / 2 ^ 30) + (4 : ℕ) * 25 / √(2 ^ 256)) ^ 2 := by
        rw [← l]; simp only [w]; unfold chainBound; rw [show (Toy.F 4 Long Long).R.more + 4 = 4 from rfl]; gcongr
        exact le_of_eq_of_le (by congr!) r
    _ ≤ _ := by rw [b, e]; norm_num

end Vrf.Vole.QWitness
