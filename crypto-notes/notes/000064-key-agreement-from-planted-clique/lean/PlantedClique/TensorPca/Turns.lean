import PlantedClique.TensorPca.Turns.Alignment
import PlantedClique.TensorPca.Turns.Lengths
import PlantedClique.TensorPca.Turns.Line

/-!
# Section 14.4. What the turns reveal

In a null run Alice enters the turns with the projection `F c` of a uniform unit vector, and Bob with a uniform unit
vector `d`. Lemma 14.8 says that the turns keep the inner product, and that each vector stays hidden even from someone
who knows the other. Each turn discards a block of coordinates, and the direction of a vector in that block stays
uniform. Up to a small power of `n`, its length there is at most the fourth root of the block's share of the dimension.
These two facts make the vector tame.

| File | Part of Lemma 14.8 | What happens there |
|-|-|-|
| `Definitions` | | The turns and the blocks, and what it means to redraw and to hide a vector. |
| `Announcing` | | A speaker may as well draw the message first and the vector second. |
| `Blocks` | (c) | A redrawn vector has its mean on the last line, and is tame if its projections are short. |
| `Backward` | (a), (b) | Read backwards, the turns draw the direction in each block after all messages. |
| `Lengths` | (c) | The projections are short, because a party listens in every other turn. |
| `Line` | first sentence | The last line keeps the inner product, and is symmetric around Bob's vector. |
| `Typical`, `Alignment` | (d) | The number ⟨d, Fξ⟩ is nearly constant. |

This file states (a), (b) and (c) for the two parties. Each statement holds for every fixed nonzero vector of the other
party, and Alice's for every fixed `F` with orthonormal rows. That takes the place of the paper's conditioning on the
other party's coins. The statements are applied to a whole null run in the folders `OneRun` and `Security`.
-/

noncomputable section

namespace PlantedClique.Pca

open Filter Matrix MeasureTheory

variable {n t : ℕ} {x y : Vec n t} {F : Matrix (Fin (n ^ t)) (Fin (n ^ (t + 1))) ℝ}

/-- For Alice, the map `F` counts as a turn of Bob. -/
theorem hearing_transpose (F : Matrix (Fin (n ^ t)) (Fin (n ^ (t + 1))) ℝ) (y : Vec n t) :
    hearing Fᵀ 1 y = (sphere _).bind fun c => (turns (F *ᵥ c) y).map fun Us => (.cons Fᵀ Us, c) := by
  rw [hearing, shell_one, transpose_transpose]

/-- Bob starts as the listener. -/
theorem listening_one (x : Vec n t) : listening 1 x = (sphere _).bind fun d => (turns x d).map fun Us => (Us, d) := by
  rw [listening, shell_one]

/-! ## The directions in the blocks are uniform -/

/-- **Lemma 14.8(a).** Alice's vector can be redrawn without changing its joint law with the messages. -/
theorem redraw_alice [NeZero n] (hF : F * Fᵀ = 1) (nonzero : y ≠ 0) :
    ((sphere _).bind fun c => (turns (F *ᵥ c) y).map fun Us => (Us, c)) =
      (sphere _).bind fun c => (turns (F *ᵥ c) y).bind fun Us => (redraw (.cons Fᵀ Us) c).map fun c' => (Us, c') := by
  have alice : Redrawable (hearing Fᵀ 1 y) := redrawable_hearing (fun _ pos => (redrawable nonzero pos).1) hF one_pos
  -- Drop the message `F` from both sides.
  have same := congrArg (Random.map · fun p => (p.1.tail, p.2)) alice
  simp only [hearing_transpose] at same
  flatten at same ⊢
  exact same.symm

/-- **Lemma 14.8(b),** second half. So can Bob's. The first half, that the turns are independent of (Y, ψ, G′), is
proved where it is used. It holds because `F c` has the same law for every `F` (`Spherical.map_mulVec_congr`). -/
theorem redraw_bob [NeZero n] (nonzero : x ≠ 0) :
    ((sphere _).bind fun d => (turns x d).map fun Us => (Us, d)) =
      (sphere _).bind fun d => (turns x d).bind fun Us => (redraw Us d).map fun d' => (Us, d') := by
  have same : Redrawable (listening 1 x) := (redrawable nonzero one_pos).2
  rw [Redrawable, listening_one] at same
  flatten at same ⊢
  exact same.symm

/-! ## The projections are short

If the messages hide a vector, then its last number is small (`Hides.abs_dotProduct_line_le`) and the redrawn vector is
tame (`Hides.tame`). So is its product with the signal (`tame_spikes`), which is what the paper states. The paper's
"with overwhelming probability" becomes "except with probability `n ^ (-C)`, for every `C` and all large `n`". -/

/-- If the bases are orthonormal with probability 1, then only the lengths can go wrong. -/
theorem pr_not_hides_le {μ : Random (Bases n t × Vec n t)} (orthonormal : ∀ᵐ p ∂μ.toMeasure, p.1.Orthonormal) :
    (μ.pr fun p => ¬Hides p.1 p.2) ≤ overshoot (√n / (t + 1)) μ :=
  Random.pr_mono_ae (orthonormal.mono fun _ h exposed low => exposed ⟨h, low⟩)

/-- **Lemma 14.8(c),** for Alice. Except with negligible probability, `F` and the turns hide her vector. -/
theorem alice_is_hidden (t C : ℕ) : ∀ᶠ n : ℕ in atTop,
    ∀ (F : Matrix (Fin (n ^ t)) (Fin (n ^ (t + 1))) ℝ) (y : Vec n t), F * Fᵀ = 1 → y ≠ 0 →
      (((sphere _).bind fun c => (turns (F *ᵥ c) y).map fun Us => (Us, c)).pr fun p => ¬Hides (.cons Fᵀ p.1) p.2)
        ≤ 1 / (n : ℝ) ^ C := by
  filter_upwards [eventually_shrinks (t + 1) C, eventually_ge_atTop 1]
    with n ⟨s, δ, shrinks, room, small⟩ hn F y hF nonzero
  have : NeZero n := ⟨by omega⟩
  have orthonormal : ∀ᵐ p ∂(hearing Fᵀ 1 y).toMeasure, p.1.Orthonormal := by
    rw [hearing_transpose]
    refine Random.ae_bind ((ae_sphere_projection_meets hF nonzero).mono fun c meet => ?_)
    exact Random.ae_map_of ((ae_turns_orthonormal meet).mono fun _ later => ⟨hF, later⟩)
  calc _ = (hearing Fᵀ 1 y).pr fun p => ¬Hides p.1 p.2 := by
        simp (disch := fun_prop) only [hearing_transpose, Random.pr_bind, Random.pr_map]
    _ ≤ overshoot (√n / ((t + 1 : ℕ) + 1)) (hearing Fᵀ 1 y) := pr_not_hides_le orthonormal
    _ ≤ (t + 1 : ℕ) * δ :=
        shrinks.overshoot_hearing_le hF one_pos (by rwa [one_mul]) fun _ _ pos => (shrinks.overshoot_le nonzero pos).1
    _ ≤ _ := small

/-- **Lemma 14.8(c),** for Bob. We count his blocks from his own space, where the paper counts from Alice's. So his
bound is weaker than the paper's by a factor of about n^(1/4). -/
theorem bob_is_hidden (t C : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ x : Vec n t, x ≠ 0 →
    (((sphere _).bind fun d => (turns x d).map fun Us => (Us, d)).pr fun p => ¬Hides p.1 p.2) ≤ 1 / (n : ℝ) ^ C := by
  filter_upwards [eventually_shrinks t C, eventually_ge_atTop 1] with n ⟨s, δ, shrinks, room, small⟩ hn x nonzero
  have : NeZero n := ⟨by omega⟩
  have orthonormal : ∀ᵐ p ∂(listening 1 x).toMeasure, p.1.Orthonormal := by
    rw [listening_one]
    refine Random.ae_bind ((ae_sphere_dotProduct_ne_zero nonzero).mono fun d meet => ?_)
    exact Random.ae_map_of (ae_turns_orthonormal meet)
  rw [← listening_one]
  calc _ ≤ overshoot (√n / (t + 1)) (listening 1 x) := pr_not_hides_le orthonormal
    _ ≤ t * δ := (shrinks.overshoot_le nonzero one_pos).2 (by rwa [one_mul])
    _ ≤ _ := small

end PlantedClique.Pca
