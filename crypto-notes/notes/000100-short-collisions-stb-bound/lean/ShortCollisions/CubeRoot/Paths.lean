import ShortCollisions.Deletion.Narrow
import ShortCollisions.MerkleDamgard.Closing

/-!
# Graphs with few maximal paths

In a narrow graph the ancestors of a vertex lie on `h + 1` lines. So it has at most `h + 1` roots above it. And an edge from `w` closes
two walks for only about `h² B T` of its possible heads: of the `B` starting points on a line above `w`, only the furthest matters.
-/

noncomputable section
namespace ShortCollisions.MD

variable {V Block : Type} [Fintype V] [Fintype Block] {H : V × Block → V} {G G₀ : V × Block → Prop} {B h : ℕ}

/-- Only `h + 1` starting points above `w` matter. Each has at most `2 T` descendants at which the two walks may meet, and each of
those has few ancestors. -/
theorem Narrow.count_closable (narrow : Narrow H G (3 * B) h) (T : ℕ) (w : V) :
    count (Closable H G B T w) ≤ (h + 1) * (2 * T * ((h + 1) * (B + 1))) := by
  obtain ⟨tops, few, small, cover⟩ := narrow.exists_tops (i := B) (by omega)
    (U := fun u => count (Reaches H G (2 * B) u) ≤ 2 * T ∧ Reaches H G B u w) fun _ hu => hu.2
  refine (count_le_mul (q := tops) (r := fun t y => ∃ v, Reaches H G (2 * B) t v ∧ Reaches H G B y v) ?_ fun t top => ?_).trans
    (mul_le_mul_of_nonneg_right few (by positivity))
  · rintro y ⟨u, hu, above, v, one, other⟩
    obtain ⟨t, top, reach⟩ := cover u ⟨hu, above⟩
    exact ⟨t, top, v, (reach.trans one).of_le (by omega), other⟩
  · exact (count_le_mul (fun _ h => h) fun v _ => narrow.count_ancestors (i := B) (by omega) v).trans
      (mul_le_mul_of_nonneg_right (small t top).1 (by positivity))

/-- A narrow graph is tame, as far as the roots of any larger graph are concerned. -/
theorem Narrow.tame (narrow : Narrow H G (3 * B) h) (sub : ∀ x, G x → G₀ x) (T : ℕ) :
    Tame H G B T (IsRoot H G₀) (h + 1) ((h + 1) * (2 * T * ((h + 1) * (B + 1)))) where
  ancestors v := le_trans (count_mono fun _ hu => ⟨fun x hx => hu.1 x (sub x hx), hu.2⟩) (narrow.count_roots le_rfl v)
  closable _ sub := (narrow.mono sub).count_closable T

end ShortCollisions.MD
