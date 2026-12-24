import Mathlib

/-! Uniform probability on a finite type. -/
open Finset
namespace UniformProbability
variable {Ω : Type*} [Fintype Ω]
open Classical in
noncomputable def Pr (p : Ω → Prop) : ℚ := ((univ.filter p).card : ℚ) / Fintype.card Ω
lemma Pr_nonneg (p : Ω → Prop) : 0 ≤ Pr p := by unfold Pr; positivity
lemma Pr_mono {p q : Ω → Prop} (h : ∀ ω, p ω → q ω) : Pr p ≤ Pr q := by
  classical
  unfold Pr
  gcongr with ω
  exact h ω
lemma Pr_false {p : Ω → Prop} (h : ∀ ω, ¬ p ω) : Pr p = 0 := by
  unfold Pr; simp [h]
lemma mf {α : Type*} {p : α → Prop} {d : DecidablePred p} {s : Finset α} {a : α}
    (h : a ∈ @Finset.filter α p d s) : p a := (@Finset.mem_filter α p d s a).1 h |>.2
end UniformProbability
