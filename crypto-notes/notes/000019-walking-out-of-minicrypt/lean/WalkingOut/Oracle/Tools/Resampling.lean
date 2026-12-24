import Mathlib
import Shared.Probability.Basic

/-!
# Drawing some entries again

A uniform table stays uniform when some of its entries are drawn again, even if the entries that are kept decide which
those are. This is how the proofs about the oracle say "this value has not been looked at, so it is still fresh".
-/

noncomputable section
namespace WalkingOut.Oracle
open Function
variable {J Ω S : Type} {V : J → Type} {P : J → Prop} {x x' y : ∀ j, V j} {j : J}

open scoped Classical in
/-- The table with the entries of `x` where `P` holds, and those of `y` elsewhere. -/
def mix (P : J → Prop) (x y : ∀ j, V j) : ∀ j, V j := {j | P j}.piecewise x y

theorem mix_pos (h : P j) : mix P x y j = x j := ite_eq_left h

theorem mix_neg (h : ¬P j) : mix P x y j = y j := ite_eq_right h

theorem mix_congr (h : ∀ j, P j → x j = x' j) (y : ∀ j, V j) : mix P x y = mix P x' y :=
  funext fun j => by by_cases kept : P j <;> simp [mix_pos, mix_neg, kept, h]

theorem mix_mix (P : J → Prop) (x y z : ∀ j, V j) : mix P (mix P x y) z = mix P x z := mix_congr (fun _ => mix_pos) z

theorem mix_update [DecidableEq J] (h : ¬P j) (x y : ∀ j, V j) (v : V j) :
    mix P x (update y j v) = update (mix P x y) j v := by
  funext i
  obtain rfl | ne := eq_or_ne i j
  · simp [mix_neg h]
  · by_cases kept : P i <;> simp [mix_pos, mix_neg, kept, ne]

section
variable [Finite J] [∀ j, Finite (V j)] [∀ j, Nonempty (V j)]

/-- Keep the entries of `x` that `keep x` selects, and draw the others again. If the selection depends only on the
entries that it keeps, the result is uniform. -/
theorem ex_mix_dep (keep : (∀ j, V j) → J → Prop) (stable : ∀ x y, keep (mix (keep x) x y) = keep x)
    (φ : (∀ j, V j) → ℝ) :
    (unif (∀ j, V j)).ex φ = (unif (∀ j, V j)).ex fun x => (unif (∀ j, V j)).ex fun y => φ (mix (keep x) x y) := by
  -- Exchanging the other entries of two tables is an involution.
  let exchange (p : (∀ j, V j) × ∀ j, V j) := (mix (keep p.1) p.1 p.2, mix (keep p.1) p.2 p.1)
  have involution : Involutive exchange := fun (x, y) => by
    ext j <;> by_cases kept : keep x j <;> simp [exchange, stable, mix_pos, mix_neg, kept]
  exact (ex_unif_comp (law_fst_of_bijective involution.bijective) φ).symm.trans (ex_unif_pair _)

theorem ex_mix (P : J → Prop) (φ : (∀ j, V j) → ℝ) :
    (unif (∀ j, V j)).ex φ = (unif (∀ j, V j)).ex fun x => (unif (∀ j, V j)).ex fun y => φ (mix P x y) :=
  ex_mix_dep (fun _ => P) (fun _ _ => rfl) φ

/-- The same holds for a table whose entries `P` are given, if the selection includes these. -/
theorem law_mix_bind_mix (x₀ : ∀ j, V j) (keep : (∀ j, V j) → J → Prop) (given : ∀ x j, P j → keep x j)
    (stable : ∀ x y, keep (mix (keep x) x y) = keep x) :
    ((law (mix P x₀)).bind fun x => law (mix (keep x) x)) = law (mix P x₀) := by
  have commute (x y z : ∀ j, V j) : mix P x₀ (mix (keep x) y z) = mix (keep x) (mix P x₀ y) z := by
    funext j
    by_cases kept : keep x j
    · by_cases h : P j <;> simp [mix_pos, mix_neg, kept, h]
    · simp [mix_neg, kept, mt (given x j) kept]
  ext φ
  simpa [commute] using
    (ex_mix_dep (fun y => keep (mix P x₀ y)) (fun y z => by rw [commute, stable]) fun y => φ (mix P x₀ y)).symm

/-- To condition on some entries is to keep them and draw the others again. -/
theorem cond_agree (P : J → Prop) (x₀ : ∀ j, V j) :
    ((unif (∀ j, V j)).cond fun x => ∀ j, P j → x j = x₀ j) = law (mix P x₀) := by
  classical
  have possible : 0 < (unif (∀ j, V j)).pr fun x => ∀ j, P j → x j = x₀ j := pr_unif_pos ⟨x₀, fun _ _ => rfl⟩
  ext φ
  rw [Law.ex_cond possible, div_eq_iff possible.ne', Law.pr_eq, ← Law.ex_const_mul, ex_mix P]
  refine Law.ex_congr _ fun x => ?_
  have kept (y) : (∀ j, P j → mix P x y j = x₀ j) ↔ ∀ j, P j → x j = x₀ j := forall₂_congr fun j h => by rw [mix_pos h]
  by_cases agree : ∀ j, P j → x j = x₀ j
  · simp only [kept, ite_eq_left agree]
    simp [mix_congr agree]
  · simp only [kept, ite_eq_right agree]
    simp

variable [DecidableEq J]

/-- An entry that is not kept may be drawn last. -/
theorem ex_fresh (free : ¬P j) (x₀ : ∀ j, V j) (φ : (∀ j, V j) → ℝ) :
    ((unif (∀ j, V j)).ex fun y => φ (mix P x₀ y)) =
      (unif (∀ j, V j)).ex fun y => (unif (V j)).ex fun v => φ (update (mix P x₀ y) j v) := by
  rw [unif_pi, Law.ex_pi_update _ j]
  simp only [mix_update free]

/-- So an event can be bounded over that entry alone. -/
theorem pr_fresh (free : ¬P j) (x₀ : ∀ j, V j) {E : (∀ j, V j) → Prop} {b : (∀ j, V j) → ℝ}
    (bound : ∀ x, ((unif (V j)).pr fun v => E (update x j v)) ≤ b x) :
    ((unif (∀ j, V j)).pr fun y => E (mix P x₀ y)) ≤ (unif (∀ j, V j)).ex fun y => b (mix P x₀ y) := by
  classical
  exact (ex_fresh free x₀ fun x => if E x then 1 else 0).trans_le (Law.ex_mono _ fun _ => bound _)

end

/-- The union bound over a list. -/
theorem pr_exists_mem_list_le (μ : Law Ω) (l : List S) {bad : S → Ω → Prop} {δ : ℝ} (each : ∀ s ∈ l, μ.pr (bad s) ≤ δ) :
    (μ.pr fun x => ∃ s ∈ l, bad s x) ≤ l.length * δ := by
  simpa only [List.exists_mem_iff_get, Fintype.card_fin] using
    μ.pr_exists_le_card_mul_const fun i => each _ (l.get_mem i)

end WalkingOut.Oracle
