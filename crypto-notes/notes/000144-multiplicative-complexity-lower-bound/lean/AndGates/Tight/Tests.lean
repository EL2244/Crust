import AndGates.Tight.Key
import AndGates.TwoInputs

/-!
# Tests (Lemma 4.3)

There are too many subspaces of dimension `k` for a union bound. But each of them contains a small one on which the key
never repeats, and there are few of those.
-/

namespace AndGates.Tight

open Complexity Module
open scoped fwdDiff

variable {n s l k : ℕ} {H : Vec n → Vec s}

/-- The point with the coordinates `z`, in the affine subspace given by a base point `E.1` and `l` directions `E.2`. -/
def pointAt {X : Type} [AddCommGroup X] [Module 𝔽₂ X] (E : X × (Fin l → X)) (z : Vec l) : X := E.1 + ∑ i, z i • E.2 i

/-- A test is a direction `d` and an affine subspace of dimension `l`, such that no two of the pairs `x, x + d`, with `x` in
the subspace, share a key. -/
structure Test (H : Vec n → Vec s) (l : ℕ) where
  d : Vec n
  E : Vec n × (Fin l → Vec n)
  ne_zero : d ≠ 0
  keys : ∀ (z z' : Vec l) (b b' : 𝔽₂), H (pointAt E z + b • d) = H (pointAt E z' + b' • d) → z = z'

/-- A function fails a test if its derivative in direction `d` is constant on the subspace. -/
def Fails (f : Vec n → 𝔽₂) (T : Test H l) : Prop := ∃ c, ∀ z, Δ_[T.d] f (pointAt T.E z) = c

private theorem Test.injective : Function.Injective fun T : Test H l => (T.d, T.E) := by
  rintro ⟨⟩ ⟨⟩ ⟨⟩
  rfl

instance : Finite (Test H l) := .of_injective _ Test.injective

theorem card_tests_le : Nat.card (Test H l) ≤ 2 ^ (n * (l + 2)) :=
  (Nat.card_le_card_of_injective _ Test.injective).trans_eq (by simp; ring)

/-- Two distinct points of a random affine subspace are independent and uniform. -/
theorem law_two_points {X : Type} [AddCommGroup X] [Module 𝔽₂ X] [Finite X] {z z' : Vec l} (ne : z ≠ z') :
    (law fun E : X × (Fin l → X) => (pointAt E z, pointAt E z')) = unif (X × X) := by
  refine law_of_surjective (.mk' (fun E : X × (Fin l → X) => (pointAt E z, pointAt E z')) fun E E' => ?_) fun ⟨a, a'⟩ => ?_
  · simp [pointAt, Finset.sum_add_distrib, add_add_add_comm]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
    refine ⟨(a - z i • (a' - a), Pi.single i (a' - a)), ?_⟩
    simp [pointAt, Pi.single_apply, ← F2.add_one_eq_of_ne hi.symm, add_smul, ← add_assoc]

/-- **Lemma 4.3.** If the key is well spread, then a function that fails no test is a disperser. -/
theorem Spread.disperser (spread : Spread k (2 / 2 ^ (2 * l + 4)) H) {f : Vec n → 𝔽₂}
    (passes : ∀ T : Test H l, ¬Fails f T) : IsDirectionalDisperser k f := by
  refine .of_not_constant fun d hd x U₀ dim constant₀ => ?_
  -- The derivative is still constant when `d` is added to the subspace.
  obtain ⟨U, mem, large, constant⟩ : ∃ U : Submodule 𝔽₂ (Vec n), d ∈ U ∧ k ≤ finrank 𝔽₂ U ∧
      ∀ u ∈ U, Δ_[d] f (x + u) = Δ_[d] f x := by
    refine ⟨U₀ ⊔ 𝔽₂ ∙ d, Submodule.mem_sup_right (Submodule.mem_span_singleton_self d),
      dim ▸ Submodule.finrank_mono le_sup_left, fun _ h => ?_⟩
    obtain ⟨u, hu, _, multiple, rfl⟩ := Submodule.mem_sup.1 h
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 multiple
    rw [← constant₀ u hu]
    obtain rfl | rfl := F2.eq_zero_or_one b
    · rw [zero_smul, add_zero]
    · rw [one_smul, ← add_assoc, fwdDiff, add_add_cancel_right, ← neg_sub, CharTwo.neg_eq, fwdDiff]
  -- In a random small subspace, two given pairs rarely share a key.
  let key (u : U) (b : 𝔽₂) := H (x + ↑(u + b • (⟨d, mem⟩ : U)))
  have rare (z z' : Vec l) (b b' : 𝔽₂) :
      ((unif (U × (Fin l → U))).pr fun E => z ≠ z' ∧ key (pointAt E z) b = key (pointAt E z') b') ≤
        2 ^ 1 / 2 ^ (2 * l + 4) := by
    obtain rfl | ne := eq_or_ne z z'
    · simpa using by positivity
    · have uniform := (law_comp (law_two_points (X := U) ne) _).trans
        (law_add_right ((b • ⟨d, mem⟩, b' • ⟨d, mem⟩) : U × U))
      rw [pow_one]
      refine le_trans ?_ ((pr_unif_comp uniform _).trans_le (spread x U large))
      exact Law.pr_mono _ fun _ h => h.2
  obtain ⟨E, hE⟩ := avoid_all _ (mul_two_pow_lt (e := 2 * l + 2) (le_of_eq (by simp; ring)) (by omega))
    fun i : Vec l × Vec l × 𝔽₂ × 𝔽₂ => rare i.1 i.2.1 i.2.2.1 i.2.2.2
  -- So one of these subspaces is a test, and `f` fails it.
  have point (z) : pointAt (x + E.1, fun i => (E.2 i : Vec n)) z = x + ↑(pointAt E z) := by simp [pointAt, add_assoc]
  refine passes ⟨d, (x + E.1, fun i => E.2 i), hd, fun z z' b b' same => ?_⟩ ⟨Δ_[d] f x, fun z => ?_⟩
  · by_contra ne
    exact hE (z, z', b, b') ⟨ne, by simpa [key, point, add_assoc] using same⟩
  · simpa only [point] using constant _ (pointAt E z).2

end AndGates.Tight
