import ThreeXors.Paper.General.Pads

/-! # The segments partition the coordinates -/

namespace ThreeXors.Paper.PadTree
variable (t : PadTree)

theorem start_strictMono : StrictMono t.start :=
  strictMono_nat_of_lt_succ fun _ => Nat.lt_add_of_pos_right (by positivity)

/-- Every coordinate lies in exactly one segment, the last one that starts at or before it. -/
theorem existsUnique_segment (x : Fin t.n) : ∃! r, x ∈ t.segment r := by
  have pos : 0 < segments t.κ := by unfold segments tiers; positivity
  obtain ⟨r, before, last⟩ := Set.exists_max_image {r : Fin (segments t.κ) | t.z * t.start r ≤ x} Fin.val
    (Set.toFinite _) ⟨⟨0, pos⟩, Nat.zero_le _⟩
  refine ⟨r, ⟨before, ?_⟩, fun r' ⟨before', after⟩ => Fin.ext ((last r' before').antisymm (not_lt.1 fun lt => ?_))⟩
  · by_contra! later
    exact Nat.not_succ_le_self _ (last ⟨r + 1, by omega⟩ later.1)
  · have := (Nat.mul_le_mul_left t.z (t.start_strictMono.monotone (Nat.add_one_le_of_lt lt))).trans before
    omega

end ThreeXors.Paper.PadTree
