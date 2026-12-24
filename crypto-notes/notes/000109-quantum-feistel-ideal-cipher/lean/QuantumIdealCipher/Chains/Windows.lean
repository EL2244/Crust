import QuantumIdealCipher.Chains.Freeness

/-! # Why the threshold is four

Complete every chain that has a known vertex. Any two of the new entries in consecutive rounds form a chain, and
sometimes three do. But fresh words cannot line up by accident, so no new chain has a window. This is Lemma 10.8 (d),
and it is why completing chains stops.

Apart from the size of a closure, it is the one place where the two constructions need different arguments. In both, `Z`
is the supposed new cycle, and it borrows the entries of three consecutive rounds from cycles `Z₀`, `Z₁` and `Z₂` that
have known vertices. -/

noncomputable section
namespace QuantumIdealCipher
open LinearMap
variable {net : Network} {V : Type} [AddCommGroup V] [Module F2 V] {F : Oracle net.roundShape V} {A : Database net V}
  {U : Submodule F2 V} {Z Z₀ Z₁ Z₂ : Cycle F} {j : ℕ}

/-- The entry of `Z` in round `j` is also the entry of `Z₀`, which has a vertex in `U`. -/
structure Cycle.Borrows (Z : Cycle F) (U : Submodule F2 V) (j : ℕ) (Z₀ : Cycle F) : Prop where
  lt : j < net.r
  touches : Z₀.Touches U
  round : Z₀.round ⟨j, lt⟩ = Z.round ⟨j, lt⟩

namespace Cycle.Borrows

theorem side (h : Z.Borrows U j Z₀) (b : Bool) : Z₀.side j b = Z.side j b := congrArg (Entry.sideWord · b) h.round

/-- A new cycle borrows consecutive entries from cycles that differ in both these rounds, since two consecutive entries
determine a cycle. -/
theorem apart (h₀ : Z.Borrows U j Z₀) (h₁ : Z.Borrows U (j + 1) Z₁) (new : ¬ Z.Touches U) (i : Fin net.r)
    (hi : i = j ∨ i = j + 1) : Z₁.round i ≠ Z₀.round i := by
  intro same
  obtain ⟨i, _⟩ := i
  obtain (rfl : i = j) | (rfl : i = j + 1) := hi
  · have : Z₁ = Z := eq_of_rounds (.inl rfl) (same.trans h₀.round) h₁.round
    exact new (this ▸ h₁.touches)
  · have : Z₀ = Z := eq_of_rounds (.inl rfl) h₀.round (same.symm.trans h₁.round)
    exact new (this ▸ h₀.touches)

theorem ne (h₀ : Z.Borrows U j Z₀) (h₁ : Z.Borrows U (j + 1) Z₁) (new : ¬ Z.Touches U) : Z₁ ≠ Z₀ :=
  fun same => h₀.apart h₁ new ⟨j, h₀.lt⟩ (.inl rfl) (by rw [same])

theorem output_eq (h : Z.Borrows U j Z₀) (d : net.d = 1) : Z₀.x (j + 1) = Z.x (j + 1) := by
  simpa [Trace.side, d] using h.side true

/-- The key of Even–Mansour is the sum of the output of one round and the input of the next. -/
theorem mask_eq (h₀ : Z.Borrows U j Z₀) (h₁ : Z.Borrows U (j + 1) Z₁) (d : net.d = 1) :
    Z.mask = Z₀.x (j + 1) + (Z₁.x (j + 1) + Z₁.mask) := by
  have input : Z₁.x (j + 1) + Z₁.mask = Z.x (j + 1) + Z.mask := by simpa [Trace.side, d] using h₁.side false
  rw [h₀.output_eq d, input, add_add_cancel_left]

end Cycle.Borrows

namespace Database.Admissible

/-! ## Feistel -/

/-- The middle one of three borrowed entries has a known input. Otherwise its output would involve an interior
coordinate of `Z₁`. But that output is the sum of the inputs of the other two, which come from other cycles. -/
theorem middle_known (h : A.Admissible F) (d : net.d = 2) (new : ¬ Z.Touches A.space) (h₀ : Z.Borrows A.space j Z₀)
    (h₁ : Z.Borrows A.space (j + 1) Z₁) (h₂ : Z.Borrows A.space (j + 2) Z₂) : Z.x (j + 2) ∈ A.space := by
  have input {i Y} (borrows : Z.Borrows A.space i Y) : Y.x (i + 1) = Z.x (i + 1) := by
    simpa [Trace.side, d] using borrows.side false
  have output : Z₁.x (j + 1) + Z₁.x (j + 3) = Z₀.x (j + 1) + Z₂.x (j + 3) := by
    rw [input h₀, input h₂]
    simpa [Trace.side, d] using h₁.side true
  rw [← input h₁]
  refine (h.isChain h₁.touches).x _ (by_contra fun off => ?_)
  obtain ⟨c, side, interior⟩ : ∃ c, (c = j + 1 ∨ c = j + 3) ∧ (A.chain Z₁).Interior c := by
    have := net.bounds
    have := (h.isChain h₁.touches).short
    have := h₂.lt
    obtain interior | interior : (A.chain Z₁).Interior (j + 1) ∨ (A.chain Z₁).Interior (j + 3) := by omega
    exacts [⟨_, .inl rfl, interior⟩, ⟨_, .inr rfl, interior⟩]
  obtain ⟨f, isolates⟩ := h.exists_isolates h₁.touches interior
  have left : f (Z₀.x (j + 1)) = 0 := (isolates.others Z₀ h₀.touches (h₀.ne h₁ new).symm).x _
  have right : f (Z₂.x (j + 3)) = 0 := (isolates.others Z₂ h₂.touches (h₁.ne h₂ new)).x _
  have sum := congrArg f output
  rw [map_add, map_add, left, right, isolates.x, isolates.x] at sum
  rcases side with rfl | rfl <;> simp at sum

/-! ## Even–Mansour -/

/-- The functional detects the coordinate `j + 1` of `Z`. On the cycles with a known vertex it vanishes at the next
coordinate, and at the same coordinate unless the cycle shares with `Z` an entry beside it. -/
structure SinglesOut (A : Database net V) (Z : Cycle F) (j : ℕ) (f : V →ₗ[F2] F2) : Prop where
  space : A.space ≤ ker f
  one : f (Z.x (j + 1)) = 1
  next : ∀ Z' : Cycle F, Z'.Touches A.space → f (Z'.x (j + 2)) = 0
  others : ∀ Z' : Cycle F, Z'.Touches A.space →
    (∀ i : Fin net.r, i = j ∨ i = j + 1 → Z'.round i ≠ Z.round i) → f (Z'.x (j + 1)) = 0

theorem singlesOut_of_isolates {f : V →ₗ[F2] F2} (isolates : Z.Isolates A.space f (j + 1)) (lt : j < net.r) :
    SinglesOut A Z j f where
  space := isolates.space
  one := isolates.one
  next Z' hZ' := by
    by_cases same : Z' = Z
    · exact same ▸ isolates.zero _ (by omega)
    · exact (isolates.others Z' hZ' same).x _
  others Z' hZ' apart := (isolates.others Z' hZ' fun same => apart ⟨j, lt⟩ (.inl rfl) (by rw [same])).x _

theorem singlesOut_of_detects {f : V →ₗ[F2] F2} {i : Fin net.r} (d : net.d = 1) (hZ : Z.Touches A.space)
    (detects : A.Detects F f (Z.round i)) (boundary : (A.chain Z).Boundary i (j + 1)) : SinglesOut A Z j f := by
  have marks := detects.marks Z hZ _ _ rfl boundary
  refine ⟨detects.space, marks.one, fun Z' hZ' => ?_, fun Z' hZ' apart => ?_⟩
  · -- The entry cannot be next to one chain by its input and to another by its output.
    refine detects.zero Z' hZ' _ fun i' same boundary' => ?_
    obtain rfl := Cycle.position_eq same
    have position : i'.val = j + 1 := by omega
    have output : Z'.x (j + 2) = Z.x (j + 2) := by
      simpa [Trace.side, d, position] using congrArg (Entry.sideWord · true) same
    have one := (detects.marks Z' hZ' _ _ same boundary').one
    rw [output, marks.zero (j + 2) (by omega)] at one
    exact zero_ne_one one
  · refine detects.zero Z' hZ' _ fun i' same _ => ?_
    obtain rfl := Cycle.position_eq same
    exact apart i' (by omega) same

/-- Every unknown coordinate has such a functional. -/
theorem exists_singlesOut (h : A.Admissible F) (d : net.d = 1) (hZ : Z.Touches A.space) (lt : j < net.r)
    (unknown : Z.x (j + 1) ∉ A.space) : ∃ f, SinglesOut A Z j f := by
  obtain interior | ⟨i, boundary⟩ := Arc.interior_or_boundary (by omega) (mt ((h.isChain hZ).x _) unknown)
  · exact (h.exists_isolates hZ interior).imp fun f isolates => singlesOut_of_isolates isolates lt
  · exact (h.exists_detects (Z.round i)).imp fun f detects => singlesOut_of_detects d hZ detects boundary

/-- Three borrowed entries give the key in two ways, from the coordinates of two different levels. No fresh word occurs
at both levels, so the key and these coordinates are known. -/
theorem touches_of_three (h : A.Admissible F) (d : net.d = 1) (h₀ : Z.Borrows A.space j Z₀)
    (h₁ : Z.Borrows A.space (j + 1) Z₁) (h₂ : Z.Borrows A.space (j + 2) Z₂) : Z.Touches A.space := by
  by_contra new
  have apart := h₀.apart h₁ new
  have equal {Y : Cycle F} {f} (hf : SinglesOut A Y j f) : f (Z₀.x (j + 1)) = f (Z₁.x (j + 1)) := by
    have keys := congrArg f ((h₀.mask_eq h₁ d).symm.trans (h₁.mask_eq h₂ d))
    have mask₁ : f Z₁.mask = 0 := hf.space h₁.touches.mask
    have mask₂ : f Z₂.mask = 0 := hf.space h₂.touches.mask
    simp only [map_add, hf.next Z₁ h₁.touches, hf.next Z₂ h₂.touches, mask₁, mask₂, add_zero] at keys
    exact xor_eq_zero.1 keys
  have known₀ : Z₀.x (j + 1) ∈ A.space := by
    by_contra unknown
    obtain ⟨f, hf⟩ := h.exists_singlesOut d h₀.touches h₀.lt unknown
    simpa [hf.one, hf.others Z₁ h₁.touches apart] using equal hf
  have known₁ : Z₁.x (j + 1) ∈ A.space := by
    by_contra unknown
    obtain ⟨f, hf⟩ := h.exists_singlesOut d h₁.touches h₀.lt unknown
    simpa [hf.one, hf.others Z₀ h₀.touches fun i hi => (apart i hi).symm] using equal hf
  refine new ⟨j + 1, h₁.lt.le, ?_, fun c _ _ => ?_⟩
  · rw [h₀.mask_eq h₁ d]
    exact add_mem known₀ (add_mem known₁ h₁.touches.mask)
  · rwa [show c = j + 1 by omega, ← h₀.output_eq d]

/-! ## Both constructions -/

/-- **Lemma 10.8 (d)**, for the extension that completes every chain. Among the entries of the completed chains, a
window that does not pass through the cipher lies on one of these chains. -/
theorem touches_of_straight_window (h : A.Admissible F) {s : ℕ} (fits : s + net.d + 2 ≤ net.r)
    (window : ∀ j : Fin net.r, s ≤ j → j < s + net.d + 2 → Z.round j ∈ roundsOf (touching F A.space)) :
    Z.Touches A.space := by
  have := net.bounds
  have borrows (k) (lt : k < net.d + 2) : ∃ Y, Z.Borrows A.space (s + k) Y := by
    obtain ⟨Y, hY, i, same⟩ := window ⟨s + k, by omega⟩ (Nat.le_add_right s k) (show s + k < _ by omega)
    obtain rfl := Cycle.position_eq same
    exact ⟨Y, _, hY, same⟩
  obtain ⟨Z₀, h₀⟩ := borrows 0 (by omega)
  obtain ⟨Z₁, h₁⟩ := borrows 1 (by omega)
  obtain ⟨Z₂, h₂⟩ := borrows 2 (by omega)
  rcases net.d_eq with d | d
  · exact h.touches_of_three d h₀ h₁ h₂
  · -- The inputs of the two middle entries make up a vertex.
    obtain ⟨Z₃, h₃⟩ := borrows 3 (by omega)
    by_contra new
    refine new ⟨s + 2, by omega, ?_⟩
    rw [Cycle.vertexIn_iff, ite_eq_left d]
    exact ⟨h.middle_known d new h₀ h₁ h₂, h.middle_known d new h₁ h₂ h₃⟩

end Database.Admissible
end QuantumIdealCipher
