import Vrf.Vole.QuantumHide.Endings
/-! # Zero knowledge against quantum queries holds for hashed trees -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Shape Fintype
theorem wholeRuns : WholeRuns := fun F e f => wholeEndRuns F .plain e f trivial
theorem leanRuns : LeanRuns := fun F e f => leanEndRuns F .plain e f trivial
theorem leanSalted : LeanSalted := fun F B f => leanEndSalted F .plain B f trivial
theorem wholeSalted : WholeSalted := fun F f => wholeEndSalted F .plain f trivial
theorem leanDerived : LeanDerived := fun F _ r G RG E wit A q d h n M => leanEndDerived F .plain r G RG E wit A q d h n M trivial
theorem lifts : Lifts := lifts_holds
theorem anewLifts : AnewLifts := anewLifts_holds
theorem leanSizes : LeanSizes := leanSizes_holds
theorem finderPlays : FinderPlays := fun _ _ _ _ _ _ _ _ _ _ _ _ A q d h n hA hn =>
  have key {a b c} (hA : A.Meets a (Law.Plain b · 1) q d h) (hn : Law.Calls c (A.tree ()).skel n) (ea : a = hashC) (eb : b = oraC)
      (ec : c = proveC) := finder_plays (ea ▸ eb ▸ hA) (fun | .other _ | .hash _ => Classical.arbitrary _ | .prove .. => none) (ec ▸ hn)
  key hA hn (funext fun c => by cases c <;> rfl) (funext fun c => by cases c <;> rfl) (funext fun c => by cases c <;> rfl)
theorem testsPublic : TestsPublic := fun S R Z G V RG wit s δ wires hw fill one => by
  simp only [Wits.answer, Functor.map_map]
  refine Nizk.map_congr_leaves (Nizk.leaves_via (hw s).2 _) fun y hy => ?_
  rcases y with _ | ⟨w, say⟩
  · rfl
  have h : R.Holds (s, say) w := (hy _ rfl).1
  simp only [Option.bind_some, Option.map_some]
  split
  · next e => rw [← e, fill _ _ h, if_pos ⟨rfl, h⟩]
  · next e => rw [if_neg fun c => e ((one _ _ _ h c.2).trans c.1)]
theorem wholeSizes : WholeSizes := fun F hS hs hC hl => by
  have c : ((card F.Seed).choose 5 : ℝ) ≤ (card F.Seed : ℝ) ^ 5 / 120 := by
    simpa [Nat.factorial] using Nat.choose_le_pow_div (α := ℝ) 5 (card F.Seed)
  have e (k : ℕ) : ((2 ^ (128 * k) : ℕ) : ℝ) = (2 ^ 128) ^ k := by rw [Nat.cast_pow, Nat.cast_ofNat, pow_mul]
  have l : ((F.tree.1.leaves ++ F.tree.2.leaves).length : ℝ) ≤ 2 ^ 15 := by exact_mod_cast hl
  have y : (card F.Seed : ℝ) = 2 ^ 128 := by rw [hS, Nat.cast_pow, Nat.cast_ofNat]
  rw [Whole.classes, hs, hC, e 2, ← y]
  have p : (0 : ℝ) < card F.Seed := by rw [y]; positivity
  calc _ ≤ (card F.Seed : ℝ) ^ 2 * 2 ^ 15 * ((card F.Seed : ℝ) ^ 5 / 120) * (1 / ((card F.Seed : ℝ) ^ 2) ^ 4 + (16 / (card F.Seed : ℝ) ^ 2) ^ 4) := by
        gcongr
    _ = 2 ^ 15 * 65537 / 120 / card F.Seed := by field_simp; ring
    _ ≤ _ := by rw [y]; norm_num
theorem keepCalls : KeepCalls := ⟨fun F => F.small.keep _, fun F => F.small.keep _⟩
end Vrf.Vole
