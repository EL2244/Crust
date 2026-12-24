import SpnFromLpn.Belt.Layout
import SpnFromLpn.Feistel.Network

/-!
# The S-boxes of one station

Every wire has to go through some S-box, yet the first two registers of a station should meet only one gate. This is what
the spare wire is for. These two registers go through the spare wires of the station's S-boxes, and the other six fill the
gates, three wires of one register to each. Then the three wires of the wanted gate change places with one such triple.
-/

noncomputable section
namespace SpnFromLpn.Belt
open Equiv

variable {k : ℕ} {W : Type} [DecidableEq W]

/-- The layout for eight registers of twelve wires. It takes the input `j` of the S-box `(c, u)` to a register and a
wire in it. -/
def pattern : Perm (Fin 8 × Fin 3 × Fin 4) where
  toFun := fun (c, u, j) =>
    if j = 3 then (.ofNat 8 (c.val % 2), u, .ofNat 4 (c.val / 2))
    else (.ofNat 8 (c.val % 2 + 2 * (u.val + 1)), .ofNat 3 j.val, .ofNat 4 (c.val / 2))
  invFun := fun (r, u, q) =>
    if r.val < 2 then (.ofNat 8 (r.val + 2 * q.val), u, 3)
    else (.ofNat 8 (r.val % 2 + 2 * q.val), .ofNat 3 (r.val / 2 - 1), .ofNat 4 u.val)
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel

/-- Use `k` copies of a layout for twelve wires side by side. -/
def sideBySide (f : Fin 8 × Fin 3 × Fin 4 → Fin 8 × Fin 3 × Fin 4) (z : Fin 8 × Register k) : Fin 8 × Register k :=
  let deck : Fin 3 × Fin k := finProdFinEquiv.symm z.2.1
  let y := f (z.1, deck.1, z.2.2)
  (y.1, finProdFinEquiv (y.2.1, deck.2), y.2.2)

/-- The layout of a station that does nothing to its first two registers. -/
def idleStation : Perm (Fin 8 × Register k) where
  toFun := sideBySide pattern
  invFun := sideBySide pattern.symm
  left_inv _ := by simp only [sideBySide, symm_apply_apply, apply_symm_apply, Prod.mk.eta]
  right_inv _ := by simp only [sideBySide, symm_apply_apply, apply_symm_apply, Prod.mk.eta]

theorem idleStation_padding (c : Fin 8) (m : Fin (3 * k)) :
    ∃ r : Fin 8, 2 ≤ r.val ∧ ∀ j, j ≠ 3 → (idleStation (c, m, j)).1 = r :=
  (by decide +kernel : ∀ c u, ∃ r : Fin 8, 2 ≤ r.val ∧ ∀ j, j ≠ 3 → (pattern (c, u, j)).1 = r) c (finProdFinEquiv.symm m).1

/-! ## Seating one gate -/

/-- The wires of two gates change places. -/
def exchange (h g : KeyedGate W) : Perm W := swap h.fst g.fst * swap h.snd g.snd * swap h.target g.target

theorem exchange_of_not_uses {h g : KeyedGate W} {w : W} (hh : ¬Uses h w) (hg : ¬Uses g w) : exchange h g w = w := by
  simp only [Uses, not_or, eq_comm (b := w)] at hh hg
  simp [exchange, swap_apply_def, hh, hg]

theorem map_exchange {h g : KeyedGate W} (hh : h.Valid) (hg : g.Valid) (apart : Apart h g) : h.map (exchange h g) = g := by
  have first := apart _ (.inl rfl)
  have second := apart _ (.inr (.inl rfl))
  simp only [Uses, not_or] at first second
  simp only [KeyedGate.map, exchange, Perm.mul_apply, swap_apply_left,
    swap_apply_of_ne_of_ne hh.2.1 (Ne.symm first.2.2), swap_apply_of_ne_of_ne hh.1 (Ne.symm first.2.1),
    swap_apply_of_ne_of_ne hh.2.2 (Ne.symm second.2.2), swap_apply_of_ne_of_ne first.2.1 hg.1.symm,
    swap_apply_of_ne_of_ne second.2.2 hg.2.2.symm, swap_apply_of_ne_of_ne first.2.2 hg.2.1.symm]

variable {g : KeyedGate (Fin 8 × Register k)}

/-- The padding gate that gives up its S-box to `g`. Any would do. -/
def displaced (g : KeyedGate (Fin 8 × Register k)) : KeyedGate (Fin 8 × Register k) :=
  (boxGate g.fst.2.1).map fun w => idleStation (0, w)

/-- The layout of a station that applies `g` to its first two registers. -/
def station (g : KeyedGate (Fin 8 × Register k)) : Perm (Fin 8 × Register k) := exchange (displaced g) g * idleStation

theorem station_gate (valid : g.Valid) (front : ∀ z, Uses g z → z.1.val < 2) :
    ((boxGate g.fst.2.1).map fun w => station g (0, w)) = g := by
  have seated : ((boxGate g.fst.2.1).map fun w => station g (0, w)) = (displaced g).map (exchange (displaced g) g) := by
    simp only [station, Perm.mul_apply]
    generalize exchange (displaced g) g = σ
    simp only [displaced, KeyedGate.map]
  refine seated.trans (map_exchange ?_ valid fun z hz hg => ?_)
  · exact (KeyedGate.valid_map fun _ _ eq => (Prod.mk.inj (idleStation.injective eq)).2).2 (boxGate_valid _)
  · obtain ⟨⟨m, j⟩, hw, rfl⟩ := uses_map.1 hz
    obtain ⟨r, back, place⟩ := idleStation_padding 0 m
    exact (front _ hg).not_ge (place j (uses_boxGate.1 hw).2 ▸ back)

theorem station_padding (front : ∀ z, Uses g z → z.1.val < 2) {c : Fin 8} {m : Fin (3 * k)}
    (other : ¬(c = 0 ∧ m = g.fst.2.1)) : ∃ r : Fin 8, 2 ≤ r.val ∧ ∀ j, j ≠ 3 → (station g (c, m, j)).1 = r := by
  obtain ⟨r, back, place⟩ := idleStation_padding c m
  refine ⟨r, back, fun j hj => ?_⟩
  rw [station, Perm.mul_apply, exchange_of_not_uses (fun hz => ?_) fun hg => (front _ hg).not_ge (place j hj ▸ back),
    place j hj]
  obtain ⟨w, hw, eq⟩ := uses_map.1 hz
  cases idleStation.injective eq
  exact other ⟨rfl, (uses_boxGate.1 hw).1⟩

end SpnFromLpn.Belt
