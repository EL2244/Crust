import CliqueCounting.Time

/-! # The time to beat: the method of Nešetřil and Poljak -/

namespace CliqueCounting

open Finset Model

/-- A `3K`-clique is a triangle whose corners are `K`-cliques, so one product counts them. The groups for `u` and `v` are empty. -/
theorem Model.Multiplies.sums_by_one_product {α τ : ℝ} {R : ℕ → Type} [∀ n, CommRing (R n)] {M : Model α R} (mul : M.Multiplies τ)
    (hτ : 2 ≤ τ) {K : ℕ} (budget : K * τ ≤ α) : M.Sums (3 * K) := by
  intro e he
  obtain ⟨W, w, sum_eq⟩ := exists_weights he 0 K K 0 K (by ring)
  have corner := Dim.tuples (α := α) K
  have empty := (Dim.tuples (α := α) 0).mono Nat.cast_zero.le
  have product : M.Has₃ fun n p x z => ∑ y, (W n).xy x y * (W n).A p x y * ((W n).y y * (W n).yz y z) :=
    mul.product hτ (empty.prod empty) corner (corner.prod empty) corner K (by simp) (by linarith) _ _
      (.mul w.xy.entry (.mul (.mul w.ux.entry w.uy.entry) w.vy.entry)) (.mul w.y.entry w.yz.entry)
  have rest : M.Has₃ fun n p x z => (W n).x x * (W n).z z * (W n).xz x z * (W n).B p x z :=
    .mul (.mul (.mul w.x.entry w.z.entry) w.xz.entry) (.mul (.mul (.mul w.vx.entry w.uz.entry) w.vz.entry) w.uv.entry)
  refine Has.congr ((Has.mul rest product).total ((empty.prod empty).prod (corner.prod corner))
    (by linarith [mul_le_mul_of_nonneg_left hτ corner.nonneg])) fun n _ => (sum_eq n).trans ?_
  exact (sum_congr rfl fun p _ => (W n).triangles_eq ..).trans (Fintype.sum_prod_type' _).symm

theorem nesetril_poljak : NesetrilPoljak := by
  intro K hK α lt
  have one : (1 : ℝ) ≤ K := by exact_mod_cast hK
  obtain ⟨τ, above, below⟩ := _root_.exists_between ((lt_div_iff₀' (one_pos.trans_le one)).2 lt)
  have hτ := two_le_ω.trans above.le
  exact ((onGraphs_multiplies _ above).sums_by_one_product hτ le_rfl).countsCliques
    (hτ.trans (le_mul_of_one_le_left (by linarith) one)) ((lt_div_iff₀' (one_pos.trans_le one)).1 below)

end CliqueCounting
