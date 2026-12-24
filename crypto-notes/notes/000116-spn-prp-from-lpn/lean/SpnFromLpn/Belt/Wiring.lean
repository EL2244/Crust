import SpnFromLpn.Belt.Station

/-!
# The bit permutation (Construction 9.13)

There is one station for each gate of the round function. The register that is left over keeps its S-boxes to itself.
-/

noncomputable section
namespace SpnFromLpn
open Equiv

variable {k ℓ : ℕ} {P : Type}

/-- The number of S-boxes: `3 k` for each place. -/
def boxes (Φ : KeyedCircuit (Register k ⊕ Register k)) : ℕ := (8 * Φ.length + 1) * (3 * k)

namespace Belt

/-- The place `c` of the station `i`. -/
def placeAt (i : Fin ℓ) (c : Fin 8) : Place ℓ := (8 * i.val + c.val : ℕ)

theorem val_placeAt (i : Fin ℓ) (c : Fin 8) : (placeAt i c).val = 8 * i.val + c.val := ZMod.val_natCast_of_lt (by omega)

theorem place_cases (p : Place ℓ) : (∃ i c, p = placeAt i c) ∨ p.val = 8 * ℓ := by
  have := p.val_lt
  refine or_iff_not_imp_right.2 fun h => ⟨⟨p.val / 8, by omega⟩, ⟨p.val % 8, by omega⟩, ?_⟩
  rw [placeAt, Nat.div_add_mod, ZMod.natCast_zmod_val]

/-- Apply `f i` within the station `i`. -/
def inStations (f : Fin ℓ → Fin 8 × P → Fin 8 × P) (z : Place ℓ × P) : Place ℓ × P :=
  if h : z.1.val / 8 < ℓ then
    let y := f ⟨z.1.val / 8, h⟩ (⟨z.1.val % 8, Nat.mod_lt _ (by decide)⟩, z.2)
    (placeAt ⟨z.1.val / 8, h⟩ y.1, y.2)
  else z

theorem inStations_placeAt (f : Fin ℓ → Fin 8 × P → Fin 8 × P) (i : Fin ℓ) (c : Fin 8) (w : P) :
    inStations f (placeAt i c, w) = (placeAt i (f i (c, w)).1, (f i (c, w)).2) := by
  have div : (placeAt i c).val / 8 = i := by rw [val_placeAt]; omega
  have mod : (placeAt i c).val % 8 = c := by rw [val_placeAt]; omega
  simp only [inStations, div, mod, i.2, dite_true, Fin.eta]

theorem inStations_last (f : Fin ℓ → Fin 8 × P → Fin 8 × P) {p : Place ℓ} (h : p.val = 8 * ℓ) (w : P) :
    inStations f (p, w) = (p, w) := dite_eq_right (show ¬p.val / 8 < ℓ by omega)

theorem inStations_symm (σ : Fin ℓ → Perm (Fin 8 × P)) :
    Function.LeftInverse (inStations fun i => (σ i).symm) (inStations fun i => σ i) := fun ⟨p, w⟩ => by
  obtain ⟨i, c, rfl⟩ | h := place_cases p
  · simp only [inStations_placeAt, Prod.mk.eta, symm_apply_apply]
  · simp only [inStations_last _ h]

/-- Put the layouts of the stations together. -/
def allStations (σ : Fin ℓ → Perm (Fin 8 × P)) : Perm (Place ℓ × P) :=
  ⟨inStations fun i => σ i, inStations fun i => (σ i).symm, inStations_symm σ, inStations_symm fun i => (σ i).symm⟩

variable (Φ : KeyedCircuit (Register k ⊕ Register k))

/-- Deal the S-boxes out to the places. -/
def deal : Fin (boxes Φ) ≃ Place Φ.length × Fin (3 * k) :=
  finProdFinEquiv.symm.trans ((ZMod.finEquiv _).toEquiv.prodCongr (.refl _))

/-- The `i`th gate of `Φ`, on the first two registers of a station. -/
def frontGate (i : Fin Φ.length) : KeyedGate (Fin 8 × Register k) := Φ[i.val].map (Sum.elim (Prod.mk 0) (Prod.mk 1))

theorem frontGate_front (i : Fin Φ.length) (z : Fin 8 × Register k) (h : Uses (frontGate Φ i) z) : z.1.val < 2 := by
  obtain ⟨u | u, -, rfl⟩ := uses_map.1 h <;> simp

/-- The position at which each input of each S-box sits. -/
def layout : Fin (boxes Φ) × Fin 4 ≃ Place Φ.length × Register k :=
  (((deal Φ).prodCongr (.refl _)).trans (prodAssoc ..)).trans (allStations fun i => station (frontGate Φ i))

theorem layout_apply (s : Fin (boxes Φ) × Fin 4) :
    layout Φ s = inStations (fun i => station (frontGate Φ i)) ((deal Φ s.1).1, (deal Φ s.1).2, s.2) := rfl

variable {Φ}

/-- The layout is a pipeline for `Φ` with padding. -/
theorem layout_pipelined (valid : ∀ g ∈ Φ, g.Valid) :
    Pipelined Φ (layout Φ) fun i => (deal Φ).symm (placeAt i 0, (frontGate Φ i).fst.2.1) where
  injective i j eq := by
    have := congrArg (·.1.val) ((deal Φ).symm.injective eq)
    simp only [val_placeAt] at this
    omega
  gate i := by
    have front : (frontGate Φ i).Valid :=
      (KeyedGate.valid_map (by rintro (u | u) (v | v) <;> simp)).2 (valid _ (List.getElem_mem i.2))
    have pair (u : Register k ⊕ Register k) :
        pairAt (8 * (i.val : Place Φ.length)) u = Prod.map (placeAt i) id (Sum.elim (Prod.mk 0) (Prod.mk 1) u) := by
      cases u <;> simp [pairAt, placeAt]
    have seated := station_gate front (frontGate_front Φ i)
    simp only [KeyedGate.map, boxGate, layout_apply, apply_symm_apply, inStations_placeAt, pair]
    generalize station (frontGate Φ i) = σ at seated ⊢
    exact congrArg (KeyedGate.map (Prod.map (placeAt i) id)) seated
  padding x other := by
    obtain ⟨⟨p, m⟩, rfl⟩ := (deal Φ).symm.surjective x
    simp only [layout_apply, apply_symm_apply, Occupied]
    obtain ⟨i, c, rfl⟩ | last := place_cases p
    · obtain ⟨r, back, place⟩ := station_padding (frontGate_front Φ i) (c := c) (m := m) fun h =>
        other ⟨i, by rw [h.1, h.2]⟩
      exact ⟨placeAt i r, fun _ _ => by rw [val_placeAt]; omega, fun j hj => by rw [inStations_placeAt, place j hj]⟩
    · exact ⟨p, by omega, fun j _ => by rw [inStations_last _ last]⟩

end Belt

/-- **The bit permutation** that carries the registers past the gates of the round function `Φ`. -/
def belt (Φ : KeyedCircuit (Register k ⊕ Register k)) : Wiring (boxes Φ) := Belt.conveyor (Belt.layout Φ)

end SpnFromLpn
