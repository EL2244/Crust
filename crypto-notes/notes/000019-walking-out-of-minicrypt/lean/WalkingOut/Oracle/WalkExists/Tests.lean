import WalkingOut.Oracle.Forest.Heights
import Shared.Complexity.Definitions.Bits

/-!
# Distinguishing on average over the oracle (Section 10.4)

Fix a few cells of a forest and draw the others. A distinguisher receives a challenge, which depends on the forest, and
then asks the forest a few composite queries. This file has the rules for comparing two such experiments.
-/

noncomputable section
namespace WalkingOut.Oracle
open Complexity Cryptography

/-- If each query of a run is answered differently with probability at most `δ`, then the output changes with
probability at most `S δ`. -/
theorem pr_output_changes_le {Q R α Ω : Type} {A : QueryAlg Q R α} {S : ℕ} (few : A.AtMost S) {μ : Law Ω} {O : Q → R}
    {O' : Ω → Q → R} {δ : ℝ} (nonneg : 0 ≤ δ) (each : ∀ q ∈ A.asked O, (μ.pr fun ω => O' ω q ≠ O q) ≤ δ) :
    (μ.pr fun ω => A.run (O' ω) ≠ A.run O) ≤ S * δ :=
  calc _ ≤ μ.pr fun ω => ∃ q ∈ A.asked O, O' ω q ≠ O q := μ.pr_mono fun ω => by contrapose!; exact QueryAlg.run_congr
    _ ≤ (A.asked O).length * δ := pr_exists_mem_list_le μ _ each
    _ ≤ S * δ := by gcongr; exact few.length_le O

namespace Forest
variable {W : Forest} {U U' : Finset W.Cell} {x₀ : W.Config}

/-! ## The random forest -/

/-- The configuration has the values of `x₀` on the fixed cells, and is uniform elsewhere. -/
def outside (U : Finset W.Cell) (x₀ : W.Config) : Law W.Config := law (patch U x₀)

/-- Some of the free values may be drawn again, if the values that are kept decide which. -/
theorem outside_bind_mix (keep : W.Config → W.Cell × Bool → Prop) (fixed : ∀ x j, Fixed U j.1 → keep x j)
    (stable : ∀ x y, keep (mix (keep x) x y) = keep x) :
    ((outside U x₀).bind fun x => law (mix (keep x) x)) = outside U x₀ := law_mix_bind_mix x₀ keep fixed stable

/-- The forest can be drawn in two stages. -/
theorem outside_bind_outside (more : U ⊆ U') : (outside U x₀).bind (outside U') = outside U x₀ :=
  outside_bind_mix (fun _ j => Fixed U' j.1) (fun _ _ => Or.imp_left (more ·)) fun _ _ => rfl

/-- The configuration `x` with new values for the cell `z`: one that names the child, and one for the correctness
bit. -/
def overwrite (x : W.Config) (z : W.Cell) (v : W.Value z × W.Value z) : W.Config :=
  Function.update (Function.update x (z, false) v.1) (z, true) v.2

/-- A cell that is not fixed may be drawn again. -/
theorem outside_bind_overwrite {z : W.Cell} (free : ¬Fixed U z) (x₀ : W.Config) :
    ((outside U x₀).bind fun x => law (overwrite x z)) = outside U x₀ := by
  have fresh (which : Bool) := ex_fresh (P := fun j : W.Cell × Bool => Fixed U j.1) (j := (z, which)) free x₀
  ext φ
  simp only [Law.ex_bind, ex_law, ex_unif_pair]
  exact ((fresh true φ).trans (fresh false fun x => (unif _).ex fun v => φ (Function.update x (z, true) v))).symm

/-! ## Distinguishers -/

variable (W) in
/-- What a distinguisher does once it has its challenge: it asks at most `S` queries, with cut-off at most `θ`. -/
structure Test (S θ : ℕ) where
  algorithm : QueryAlg W.Query W.Answer F2
  few : algorithm.AtMost S
  shallow : algorithm.Within (CutOff θ)

variable {A B Ξ : Type} {S θ : ℕ}

/-- The output of the distinguisher `D`, when the configuration is drawn from `μ` and then the challenge is drawn. -/
def verdict (μ : Law W.Config) (D : A → W.Test S θ) (challenge : W.Config → Law A) : Law F2 :=
  μ.bind fun x => (challenge x).map fun a => (D a).algorithm.run (answer x)

theorem verdict_bind (μ : Law W.Config) (D : A → W.Test S θ) (coins : Law Ξ) (challenge : Ξ → W.Config → Law A) :
    verdict μ D (fun x => coins.bind (challenge · x)) = coins.bind fun ξ => verdict μ D (challenge ξ) :=
  μ.bind_comm coins fun x ξ => (challenge ξ x).map fun a => (D a).algorithm.run (answer x)

/-- On average over `μ`, no such distinguisher tells the two challenges apart with advantage above `ε`. -/
def Alike (μ : Law W.Config) (S θ : ℕ) (ε : ℝ) (left right : W.Config → Law A) : Prop :=
  ∀ D : A → W.Test S θ, Close ε (verdict μ D left) (verdict μ D right)

namespace Alike
variable {μ : Law W.Config} {ε δ : ℝ} {left middle right left' right' : W.Config → Law A}

theorem mono (h : Alike μ S θ ε left right) (le : ε ≤ δ) : Alike μ S θ δ left right := fun D => (h D).mono le

theorem symm (h : Alike μ S θ ε left right) : Alike μ S θ ε right left := fun D => (h D).symm

theorem trans (h : Alike μ S θ ε left middle) (h' : Alike μ S θ δ middle right) : Alike μ S θ (ε + δ) left right :=
  fun D => (h D).trans (h' D)

theorem map (h : Alike μ S θ ε left right) (f : A → B) :
    Alike μ S θ ε (fun x => (left x).map f) fun x => (right x).map f := fun D => h fun a => D (f a)

/-- Some coins of the challenge may be fixed first. -/
theorem bind (coins : Law Ξ) {left right : Ξ → W.Config → Law A} (each : ∀ ξ, Alike μ S θ ε (left ξ) (right ξ)) :
    Alike μ S θ ε (fun x => coins.bind (left · x)) fun x => coins.bind (right · x) := fun D => by
  simpa only [verdict_bind] using Close.bind coins fun ξ => each ξ D

/-- The same, if a rare choice of those coins has to be left out. -/
theorem given_coins {coins : Law Ξ} {left right : Ξ → W.Config → Law A} {bad : Ξ → Prop} (rare : coins.pr bad ≤ δ)
    (nonneg : 0 ≤ ε) (each : ∀ ξ, ¬bad ξ → Alike μ S θ ε (left ξ) (right ξ)) :
    Alike μ S θ (ε + δ) (fun x => coins.bind (left · x)) fun x => coins.bind (right · x) := fun D => by
  rw [verdict_bind, verdict_bind]
  exact (Close.bind_of_bad coins nonneg fun ξ good => each ξ good D).mono (add_le_add le_rfl rare)

/-- Likewise, more cells may be fixed first. -/
theorem given_cells {bad : W.Config → Prop} (more : U ⊆ U') (rare : (outside U x₀).pr bad ≤ δ) (nonneg : 0 ≤ ε)
    (each : ∀ x, ¬bad x → Alike (outside U' x) S θ ε left right) :
    Alike (outside U x₀) S θ (ε + δ) left right := fun D => by
  rw [← outside_bind_outside more]
  exact (Close.bind_of_bad (outside U x₀) nonneg fun x good => each x good D).mono (add_le_add le_rfl rare)

theorem congr (h : Alike (outside U x₀) S θ ε left right) (same_left : ∀ y, left' (patch U x₀ y) = left (patch U x₀ y))
    (same_right : ∀ y, right' (patch U x₀ y) = right (patch U x₀ y)) : Alike (outside U x₀) S θ ε left' right' :=
  fun D => by simpa only [verdict, outside, law_bind, same_left, same_right] using h D

end Alike
end Forest
end WalkingOut.Oracle
