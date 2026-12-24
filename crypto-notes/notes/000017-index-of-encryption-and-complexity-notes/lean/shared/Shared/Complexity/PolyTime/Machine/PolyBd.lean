import Shared.Complexity.Definitions.Classes
import Shared.Complexity.PolyTime.Machine.Poly
import Shared.Complexity.PolyTime.Calculus.Loop

/-! Polynomial bounds of the calculus compared with polynomially bounded functions on the natural numbers. -/

noncomputable section

namespace Complexity

open scoped Complexity.PolyBd

universe u

variable {α : Type u} {e : α → Tree} {s : ℕ → ℕ} {n t : α → ℕ}

/-- A polynomially bounded function applied to a bounded number gives a bounded number. -/
theorem PBound.polyBd (hn : PBound e n) (hs : PolyBd s) : PBound e fun a => s (n a) :=
  let ⟨a, d, h⟩ := hs
  ((PBound.const a).mul ((hn.add (.const 1)).pow d)).of_le fun _ => h _

/-- A quantity bounded in terms of a number is at most a polynomially bounded function of that number. -/
theorem PBound.exists_polyBd (h : PBound (fun a => enc (t a)) n) : ∃ s, PolyBd s ∧ ∀ a, n a ≤ s (t a) :=
  let ⟨c, hc⟩ := h
  ⟨fun t => (2 * t + 1 + 1) ^ c, by poly_bd, fun a => by simpa only [Complexity.size_enc_nat] using hc a⟩

theorem pbound_iff_polyBd : PBound enc s ↔ PolyBd s :=
  ⟨fun h => let ⟨_, hs, le⟩ := h.exists_polyBd (t := id); hs.of_le le, PTime.self.pbound.polyBd⟩

/-- A quantity bounded in terms of a number is at most a bound of the canonical form in that number. -/
theorem PBound.exists_le_poly (h : PBound (fun a => enc (t a)) n) (c₀ : ℕ) : ∃ c ≥ c₀, ∀ a, n a ≤ poly c (t a) :=
  let ⟨_, hs, le⟩ := h.exists_polyBd
  let ⟨c, hc⟩ := hs.le_canon
  ⟨c + c₀, c₀.le_add_left c, fun a => ((le a).trans (hc _)).trans (PolyBd.canon_mono (c.le_add_right c₀) _)⟩

end Complexity
