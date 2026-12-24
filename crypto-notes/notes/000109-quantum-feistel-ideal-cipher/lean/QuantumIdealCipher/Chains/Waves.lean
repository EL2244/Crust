import QuantumIdealCipher.Chains.Closure

/-! # For Even–Mansour, the completions come in two waves

This is the count in Lemma A.1. Any two entries of consecutive rounds lie on a cycle, with the key that links them, so
`t` entries can set off `t²` completions. This is the first wave. It can give a chain of a single entry both its
neighbours, and the second wave completes these chains. A chain of the second wave had its neighbours already, so its
completion adds only interior entries, and sets off nothing else. -/

noncomputable section
namespace QuantumIdealCipher
variable {net : Network} {V : Type} [AddCommGroup V] {F : Oracle net.roundShape V} {Q R : Set (net.Round V)}
  {Z : Cycle F}

theorem ncard_roundsOf_le {𝒵 : Set (Cycle F)} (finite : 𝒵.Finite) : (roundsOf 𝒵).ncard ≤ 𝒵.ncard * net.r := by
  have pairs := finite.prod (Set.finite_univ (α := Fin net.r))
  have sub : roundsOf 𝒵 ⊆ (fun q : Cycle F × Fin net.r => q.1.round q.2) '' 𝒵 ×ˢ Set.univ :=
    fun _ ⟨Z, hZ, j, same⟩ => ⟨(Z, j), ⟨hZ, trivial⟩, same⟩
  simpa [Set.ncard_prod] using (Set.ncard_le_ncard sub (pairs.image _)).trans (Set.ncard_image_le pairs)

/-- The cycles on which an entry of `Q` is followed by an entry of `R`. -/
def linking (F : Oracle net.roundShape V) (Q R : Set (net.Round V)) : Set (Cycle F) :=
  {Z | ∃ i j : Fin net.r, j.val = i + 1 ∧ Z.round i ∈ Q ∧ Z.round j ∈ R}

/-- The entries after every chain of at least two has been completed. -/
def firstWave (F : Oracle net.roundShape V) (Q : Set (net.Round V)) : Set (net.Round V) := Q ∪ roundsOf (linking F Q Q)

variable [Module F2 V] {A : Database net V}

/-- The two entries determine the cycle. -/
theorem ncard_linking_le (hQ : Q.Finite) (hR : R.Finite) :
    (linking F Q R).Finite ∧ (linking F Q R).ncard ≤ Q.ncard * R.ncard := by
  have positions (Z : Cycle F) :
      ∃ i j : Fin net.r, Z ∈ linking F Q R → j.val = i + 1 ∧ Z.round i ∈ Q ∧ Z.round j ∈ R := by
    obtain ⟨i, j, links⟩ | no := em (Z ∈ linking F Q R)
    exacts [⟨i, j, fun _ => links⟩, ⟨0, 0, fun yes => (no yes).elim⟩]
  choose i j spec using positions
  have injective : Set.InjOn (fun Z : Cycle F => (Z.round (i Z), Z.round (j Z))) (linking F Q R) := by
    intro Z hZ Z' _ same
    obtain ⟨first, second⟩ := Prod.mk.inj same
    rw [← Cycle.position_eq first] at first
    rw [← Cycle.position_eq second] at second
    exact Cycle.eq_of_rounds (.inl (spec Z hZ).1) first second
  refine ⟨(hQ.prod hR).of_injOn (fun Z hZ => (spec Z hZ).2) injective, ?_⟩
  rw [← Set.ncard_prod]
  exact Set.ncard_le_ncard_of_injOn _ (fun Z hZ => (spec Z hZ).2) injective (hQ.prod hR)

namespace Database

/-- The cycle links an old entry to one of the first wave, and its chain has its neighbours after that wave. -/
structure InSecondWave (A : Database net V) (Z : Cycle F) : Prop extends A.Anchors Z where
  links : Z ∈ linking F A.rounds (firstWave F A.rounds)
  near : ∀ j : Fin net.r, (A.chain Z).NearRound j → Z.round j ∈ firstWave F A.rounds

namespace Admissible

/-- The second wave adds nothing to any other cycle. -/
theorem mem_firstWave (h : A.Admissible F) (hZ : Z.Touches A.space) (other : ¬ A.InSecondWave Z) {j : Fin net.r}
    (mem : Z.round j ∈ A.rounds ∪ roundsOf {Y : Cycle F | A.InSecondWave Y}) :
    (A.chain Z).NearRound j ∧ Z.round j ∈ firstWave F A.rounds := by
  obtain old | ⟨Y, (hY : A.InSecondWave Y), j', same⟩ := mem
  · exact ⟨.inl ((h.round_mem_iff hZ).1 old), .inl old⟩
  obtain rfl := Cycle.position_eq same
  refine ⟨?_, same ▸ hY.near _ ?_⟩ <;> by_contra far
  · exact other (h.interior_private hZ hY.touches far same ▸ hY)
  · exact other (h.interior_private hY.touches hZ far same.symm ▸ hY)

/-- So there is no third wave. -/
theorem inSecondWave_of_window (h : A.Admissible F) (noCiphers : A.ciphers = ∅) (d : net.d = 1)
    (window : Z.HasWindow (A.rounds ∪ roundsOf {Y : Cycle F | A.InSecondWave Y})) : A.InSecondWave Z := by
  have := net.bounds
  have anchors := (h.growsTo.union fun _ => InSecondWave.toAnchors).anchors_of_window window
  have chain := h.isChain anchors.touches
  have := anchors.nonempty
  have straight : ¬ (A.chain Z).Wraps := fun wraps => (noCiphers ▸ chain.wraps wraps : _ ∈ (∅ : Set _))
  obtain ⟨i, hi⟩ : ∃ i : Fin net.r, i.val = (A.chain Z).first := ⟨⟨(A.chain Z).first, by omega⟩, rfl⟩
  have first : Z.round i ∈ A.rounds := chain.round i (by omega)
  by_cases long : i + 2 ≤ (A.chain Z).last.val
  · -- A chain of two entries is completed in the first wave.
    obtain ⟨j, next⟩ : ∃ j : Fin net.r, j.val = i + 1 := ⟨⟨i + 1, by omega⟩, rfl⟩
    have second : Z.round j ∈ A.rounds := chain.round j (by omega)
    exact ⟨anchors, ⟨i, j, next, first, .inl second⟩, fun k _ => .inr ⟨Z, ⟨i, j, next, first, second⟩, k, rfl⟩⟩
  -- Otherwise the window consists of one old entry and its two neighbours.
  by_contra other
  obtain ⟨s, window⟩ := window
  have present (j : Fin net.r) (inside : net.InWindow s j) := h.mem_firstWave anchors.touches other (window j inside)
  have beside (j) (lt : j < net.r) (inside : net.InWindow s j) : i ≤ j + 1 ∧ j ≤ i + 1 := by
    have : (A.chain Z).NearRound j := (present ⟨j, lt⟩ inside).1
    omega
  have := beside s s.2 (by omega)
  have fits : s + 2 < net.r := by
    have := beside 0
    omega
  have := beside (s + 2) fits (by omega)
  refine other ⟨anchors, ⟨i, ⟨s + 2, fits⟩, ?_, first, (present _ ?_).2⟩, fun j _ => (present j (by omega)).2⟩ <;>
    dsimp only <;> omega

/-- **The count behind Lemma A.1**, where the paper has `3 t³`. The closure of `t` round entries has at most
`(r + 1) t³` complete cycles. -/
theorem ncard_cycles_le_cube (h : A.Admissible F) (noCiphers : A.ciphers = ∅) (d : net.d = 1) {t : ℕ}
    (size : A.rounds.ncard ≤ t) : (cycles F (generated F A.rounds)).ncard ≤ (net.r + 1) * t ^ 3 := by
  have finite : A.rounds.Finite := h.growsTo.finite
  have closure : generated F A.rounds ⊆ A.rounds ∪ roundsOf {Y : Cycle F | A.InSecondWave Y} :=
    generated_subset Set.subset_union_left fun Z window j =>
      .inr ⟨Z, h.inSecondWave_of_window noCiphers d window, j, rfl⟩
  have links : cycles F (generated F A.rounds) ⊆ linking F A.rounds (firstWave F A.rounds) := fun Z complete =>
    (h.inSecondWave_of_window noCiphers d ((hasWindow_of_mem_cycles complete).mono closure)).links
  obtain ⟨firstFinite, first⟩ := ncard_linking_le (F := F) finite finite
  obtain ⟨secondFinite, second⟩ :=
    ncard_linking_le (F := F) (R := firstWave F A.rounds) finite (finite.union (roundsOf_finite firstFinite))
  have wave : (firstWave F A.rounds).ncard ≤ t * t + t * t * net.r :=
    calc _ ≤ A.rounds.ncard + (roundsOf (linking F A.rounds A.rounds)).ncard := Set.ncard_union_le _ _
      _ ≤ t * t + (linking F A.rounds A.rounds).ncard * net.r :=
        Nat.add_le_add (size.trans (Nat.le_mul_self t)) (ncard_roundsOf_le firstFinite)
      _ ≤ t * t + t * t * net.r := by
        gcongr
        exact first.trans (Nat.mul_le_mul size size)
  calc _ ≤ A.rounds.ncard * (firstWave F A.rounds).ncard := (Set.ncard_le_ncard links secondFinite).trans second
    _ ≤ t * (t * t + t * t * net.r) := Nat.mul_le_mul size wave
    _ = (net.r + 1) * t ^ 3 := by ring

end Admissible
end Database
end QuantumIdealCipher
