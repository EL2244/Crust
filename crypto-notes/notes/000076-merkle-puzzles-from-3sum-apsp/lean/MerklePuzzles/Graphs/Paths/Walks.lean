import MerklePuzzles.Definitions.Problems

/-! # Walks with a bounded number of edges -/

namespace MerklePuzzles

variable {n W k l : ℕ} {G : WeightedDigraph n W} {u v z : Fin n} {d e : ℤ}

/-- `Within G u k v d`: some walk from `u` to `v` with at most `k` edges has the weight `d`. -/
inductive Within (G : WeightedDigraph n W) (u : Fin n) : ℕ → Fin n → ℤ → Prop
  | nil {k : ℕ} : Within G u k u 0
  | step {k : ℕ} {z v : Fin n} {d : ℤ} {w : Bounded W} :
      Within G u k z d → G z v = some w → Within G u (k + 1) v (d + w)

namespace Within

theorem walk (h : Within G u k v d) : Walk G u v d := by
  induction h with
  | nil => exact .nil
  | step _ edge ih => exact ih.step edge

theorem mono (h : Within G u k v d) (le : k ≤ l) : Within G u l v d := by
  induction h generalizing l with
  | nil => exact nil
  | step _ edge ih =>
    obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    exact (ih (by omega)).step edge

theorem bound (h : Within G u k v d) : |d| ≤ (k * W : ℕ) := by
  induction h with
  | nil => rw [abs_zero]; omega
  | @step _ _ _ d w _ _ ih =>
    push_cast at ih ⊢
    linarith [abs_add_le d w, w.2]

theorem append (h : Within G u k z d) (h' : Within G z l v e) : Within G u (k + l) v (d + e) := by
  induction h' with
  | nil => rw [add_zero]; exact h.mono (by omega)
  | step _ edge ih => rw [← add_assoc d]; exact ih.step edge

theorem split (h : Within G u (k + l) v d) : ∃ z e, Within G u k z e ∧ Within G z l v (d - e) := by
  induction l generalizing v d with
  | zero => exact ⟨v, d, h, sub_self d ▸ nil⟩
  | succ l ih =>
    change Within G u (k + l + 1) v d at h
    generalize total : k + l = m at h ih
    cases h with
    | nil => exact ⟨u, 0, nil, nil⟩
    | step h edge =>
      obtain ⟨z, e, start, rest⟩ := ih h
      exact ⟨z, e, start, by rw [add_sub_right_comm]; exact rest.step edge⟩

theorem one_iff : Within G u 1 v d ↔ (u = v ∧ d = 0) ∨ ∃ w, G u v = some w ∧ d = w := by
  constructor
  · intro h
    cases h with
    | nil => exact .inl ⟨rfl, rfl⟩
    | step h edge => cases h; exact .inr ⟨_, edge, zero_add _⟩
  · rintro (⟨rfl, rfl⟩ | ⟨w, edge, rfl⟩)
    · exact nil
    · simpa using (nil (k := 0)).step edge

end Within

/-- A walk that repeats no vertex, with the set of its vertices. -/
private inductive Path (G : WeightedDigraph n W) (u : Fin n) : Finset (Fin n) → Fin n → ℤ → Prop
  | nil : Path G u {u} u 0
  | step {S z v d} {w : Bounded W} : Path G u S z d → v ∉ S → G z v = some w → Path G u (insert v S) v (d + w)

private theorem path_within {S} (h : Path G u S v d) : Within G u S.card v d := by
  induction h with
  | nil => exact .nil
  | step _ new edge ih => rw [Finset.card_insert_of_notMem new]; exact ih.step edge

private theorem path_through {S} (h : Path G u S z d) (mem : v ∈ S) : ∃ S' e, Path G u S' v e ∧ Walk G v z (d - e) := by
  induction h with
  | nil => cases Finset.mem_singleton.1 mem; exact ⟨_, 0, .nil, .nil⟩
  | step h new edge ih =>
    rcases Finset.mem_insert.1 mem with rfl | mem
    · exact ⟨_, _, h.step new edge, by rw [sub_self]; exact .nil⟩
    · obtain ⟨S', e, path, rest⟩ := ih mem
      exact ⟨S', e, path, by rw [add_sub_right_comm]; exact rest.step edge⟩

/-- If there is no negative cycle, then cutting out the cycles of a walk does not make it heavier. -/
theorem Walk.shorten (cycles : ∀ u d, Walk G u u d → 0 ≤ d) (h : Walk G u v d) : ∃ e ≤ d, Within G u n v e := by
  suffices ∃ e ≤ d, ∃ S, Path G u S v e from
    let ⟨e, le, S, path⟩ := this
    ⟨e, le, (path_within path).mono (by simpa using S.card_le_univ)⟩
  induction h with
  | nil => exact ⟨0, le_rfl, _, .nil⟩
  | @step z v d w _ edge ih =>
    obtain ⟨e, le, S, path⟩ := ih
    by_cases mem : v ∈ S
    · obtain ⟨S', e', path', rest⟩ := path_through path mem
      exact ⟨e', by linarith [cycles _ _ (rest.step edge)], S', path'⟩
    · exact ⟨e + w, by linarith, _, path.step mem edge⟩

end MerklePuzzles
