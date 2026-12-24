import Vrf.Symmetric.Rows.Proof.QuantumFigures
/-! # The AES-sum VRF at the page's sets -/
noncomputable section
namespace Vrf.Symmetric.Rows.QFig
open Classical Vrf.Core Vole Qrom Fintype AsconVrf
open Common hiding beside right
theorem sumFigure : SumFigure := by
  intro In _ x hx Γ hΓ z r κ i e g R C co sa L D Y μ A q l h n ct s hn W hW S a δ
  obtain ⟨p, am, t⟩ : (x.1, x.2.1) ∈ pairs ∧ Ample x.2.1 15 ∧ 128 ≤ 8 * x.2.2 * x.1 := by clear * - hx; revert x; decide +kernel
  have v := even p hΓ
  clear hΓ
  obtain ⟨β⟩ := basis v
  have := (sum_meets (In := In)).finite.1
  have fs : Finite R.St := Finite.of_injective (β := In × R.PK × R.Val × R.D × R.H) (fun s => (s.x, s.pk, s.y, s.d, s.h))
    fun ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h => by cases h; rfl
  have fin : Finite (Pt (S := L.S) L.R L.X) := @Quantum.Witness.finite_pt L.S L.R L.X fs _ _ _ (inferInstanceAs (Finite Unit)) (inferInstanceAs (Finite Unit)) _ _ _ _
  have n' : (n : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hn
  have gr : L.R.Graded (L.dm + 1) := C.graded (d := Size.dm 15 + 1) (Aes.exacts Γ.K In).1.graded
  have hq := leanRuns L e ⟨v.exact, gr, fin, trivial⟩ rfl
  have k₀ := sumQuantum In Γ x.2.2 z co sa (running (S := L.S) L.R L.X e) e rfl false _ ⟨β⟩ hq
  have k := (k₀ Y μ A q l h n ct s hn (hW.trans (by norm_num))).1
  have m : work q l h ≤ W := by unfold W Core.work; gcongr; linarith [n.cast_nonneg (α := ℝ)]
  have f : δ ≤ a + 2 * √(W / 2 ^ 128) + √(W / 2 ^ 256) + (3 * W + 1) / 2 ^ 128 + 1 / 2 ^ 53 :=
    join₂ k (run_figure L e v am g (card_fin _) (Real.card_bits _) t rfl rfl (Proof.work_nonneg ..) m hW n')
  refine ⟨f, fun w => close (n := 1) (by norm_num) w (f.trans ?_)⟩
  have := Real.sqrt_nonneg (W / 2 ^ 256)
  have : (1 : ℝ) / 2 ^ 53 ≤ 1 / 2 ^ 39 := by norm_num
  linarith
end Vrf.Symmetric.Rows.QFig
