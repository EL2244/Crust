import AESIndependence.Rounds.Layers
import AESIndependence.Angles.CosineRules

/-!
# Three keys work on each column separately

A key slides past the linear layer next to it. So two rounds, with their three keys, are the super boxes of all columns
side by side, followed by a linear map. If the keys around each S-box mix its word, then the super box is governed by
one angle, between the even permutations of the words before the matrix and those after it.
-/

noncomputable section
namespace AESIndependence
open Equiv
open Subgroup (normalizer)

variable {W : Type} [AddCommGroup W] {m a t : ℕ}

theorem moveWords_normalizes (σ : Perm (Fin m × Fin a)) :
    moveWords (W := W) σ ∈ normalizer (translations (Fin m → Fin a → W)) :=
  linear_normalizes (V := Fin m → Fin a → W) ⟨moveWords σ, fun _ _ => rfl⟩

/-- The super box of the input column `c`. Its second S-boxes are those of the positions to which its words move. -/
def Cipher.superBox (C : Cipher W m a) (c : Fin m) : List (Perm (Fin a → W)) :=
  AESIndependence.superBox (C.sbox c) (C.mix c) fun i => C.sbox (C.shuffle (c, i)).1 (C.shuffle (c, i)).2

variable [Fintype W] [DecidableEq W]

/-- If every super box mixes its column, then two rounds mix all input columns. -/
theorem Cipher.mixes_two_rounds (C : Cipher W m a) {Λ : ℝ} (hΛ : Λ ^ 2 ≤ 1)
    (h : ∀ c, Mixes (C.superBox c) t (alternatingGroup _) Λ) :
    Mixes [C.round, C.round] t (each (Fin m) (alternatingGroup (Fin a → W))) Λ := fun f => by
  let first (c : Fin m) : Perm (Fin a → W) := (C.mix c).toEquiv * layer (C.sbox c)
  let second (c : Fin m) : Perm (Fin a → W) := layer fun i => C.sbox (C.shuffle (c, i)).1 (C.shuffle (c, i)).2
  have move := moveWords_normalizes (W := W) C.shuffle
  have mix : layer (fun c => (C.mix c).toEquiv) ∈ normalizer (translations (Fin m → Fin a → W)) :=
    linear_normalizes (.piCongrRight C.mix)
  have round_one : C.round = moveWords C.shuffle * layer first := rfl
  have round_two : C.round * moveWords C.shuffle =
      moveWords C.shuffle * layer (fun c => (C.mix c).toEquiv) * moveWords C.shuffle * layer second := by
    rw [Cipher.round, mul_assoc _ _ (moveWords _), mul_assoc _ _ (layer second)]
    congr 1
    ext x c i
    simp [moveWords, second, Function.uncurry_def]
  have boxes : Mixes [layer first, layer second] t _ Λ := Mixes.layer [first, second] h hΛ
  have after_one := (tuples _ t).keyed_mul_left move (layer first) f
  rw [← round_one] at after_one
  rw [OrthRep.keyed_pair, after_one, ← OrthRep.keyed_mul_right _ move, round_two,
    OrthRep.keyed_mul_left _ (mul_mem (mul_mem move mix) move), OrthRep.norm_map, ← OrthRep.keyed_pair]
  exact boxes f

/-- **Section 11.1.** Let every S-box mix its word with the factor `α`, and let `μ` be the cosine between the even
permutations of the words before and after `M`. Then the super box mixes its column with the larger root `Λ` of
`Λ² = α² + (1 - α²) μ Λ`. -/
theorem mixes_superBox {S S' : Fin a → Perm W} {M : (Fin a → W) ≃+ (Fin a → W)} {α μ Λ : ℝ}
    (hS : ∀ i, Mixes [S i] t (alternatingGroup W) α) (hS' : ∀ i, Mixes [S' i] t (alternatingGroup W) α)
    (angle : CosLE (alternatingGroup (Fin a → W)) (each _ (alternatingGroup W))
      (after (M.toEquiv : Perm _) (each _ (alternatingGroup W))) μ)
    (hα : α ^ 2 ≤ 1) (hμ : 0 < μ) (hΛ : 0 < Λ) (root : α ^ 2 + (1 - α ^ 2) * μ * Λ ≤ Λ ^ 2) :
    Mixes (superBox S M S') t (alternatingGroup (Fin a → W)) Λ := .of_kernel_alternating fun f hf => by
  set ρ := tuples (Fin a → W) t
  have before : Mixes [(layer S)⁻¹] t (each _ (alternatingGroup W)) α :=
    Mixes.layer [fun i => (S i)⁻¹] (fun i => (hS i).inv) hα
  have behind : Damps (ρ.keyed [layer S'] ∘ₗ ρ M.toEquiv)
      (ρ.avg (after (M.toEquiv : Perm _) (each _ (alternatingGroup W)))) α := fun f => by
    rw [← ρ.norm_map M.toEquiv f, ← ρ.norm_map M.toEquiv (ρ.avg _ f), ρ.map_avg_after]
    exact Mixes.layer [S'] hS' hα _
  rw [superBox, ρ.keyed_pair, ρ.keyed_mul_left (linear_normalizes M)]
  refine before.damps.at_angle behind (ρ.inner_keyed (layer S)) (ρ.isProjection _) (ρ.isProjection _).norm_le hα hμ hΛ
    root (angle.symm.norm_avg_le ρ (ρ.fixed_avg _ _) ?_)
  rw [ρ.avg_avg_of_ge angle.right_le, ρ.avg_alternating_keyed, hf, map_zero]

end AESIndependence
