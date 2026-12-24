import Superquadratic.Hiding.Labelings
/-!
# Computing with potentials

A label records only differences of the potential. So a function of the column can be moved between the potential and σ
without changing any tile (`tile_gauge`). In a decoy the entry of zone z enters through σ, and in a version through the
step χ_z of the potential. Near zone z these come to the same (`topRow_eq_step`).
-/
namespace Superquadratic
variable [Parameters] {T : Tables} {x y v : Site} {p p' Ψ Ψ' : Site → Word} {σ σ' : ZMod width → Word}

/-- The tile at y depends only on the values on B(y, 2), and a function G of the column can be moved from the potential
to σ. -/
theorem tile_gauge (G : Site → Word) (vertical : ∀ v, G v.up = G v)
    (h : ∀ v, y.dist v ≤ 2 → p v = p' v ∧ Ψ v = Ψ' v + G v ∧ σ v.column + G v + G v.right = σ' v.column) :
    tile (Λ p Ψ σ) y = tile (Λ p' Ψ' σ') y := by
  funext c part
  have close : y.dist (y.corner c) ≤ 1 := by
    cases c
    exacts [by simp [Site.corner], y.dist_right_le, y.dist_up_le, Site.dist_le_of_shift 1
      (by simp [Site.corner, Site.right, Site.up]) le_rfl (by simp [Site.corner, Site.right, Site.up]; omega)]
  unfold tile
  generalize y.corner c = v at close
  obtain ⟨ids, here, source⟩ := h v (by omega)
  obtain ⟨-, right, -⟩ := h v.right ((y.dist_triangle v _).trans (Nat.add_le_add close v.dist_right_le))
  obtain ⟨-, up, -⟩ := h v.up ((y.dist_triangle v _).trans (Nat.add_le_add close v.dist_up_le))
  cases part <;> simp only [Λ]
  · exact ids
  · linear_combination here + right + source
  · linear_combination here + up + vertical v + ZModModule.add_self (G v)

theorem tile_Λ_congr (h : ∀ v, y.dist v ≤ 2 → p v = p' v ∧ Ψ v = Ψ' v ∧ σ v.column = σ' v.column) :
    tile (Λ p Ψ σ) y = tile (Λ p' Ψ' σ') y :=
  tile_gauge 0 (fun _ => rfl) (by simpa using h)

/-! ## The entry that a zone reads -/

/-- The top row of a decoy with identifiers p. -/
def topRow (T : Tables) (p : Site → Word) (c : ZMod width) : Word :=
  let x : Site := ⟨c, Fin.last H⟩
  if x = topMiddle x.zone then entry T x.zone (selected p x.zone) else 0

theorem decoy_eq (T : Tables) (d : Seed) :
    decoy T d = Λ d.1 (fun x => if x.height.val < H then d.2 x else 0) (topRow T d.1) := rfl

theorem topRow_column : topRow T p v.column = if v.offset = w then entry T v.zone (selected p v.zone) else 0 :=
  if_congr (Site.eq_topMiddle_iff.trans ⟨fun h => h.2.1, fun h => ⟨rfl, h, rfl⟩⟩) rfl rfl

theorem pastMiddle_iff {z : Zone} : PastMiddle z v ↔ (v.zone = z ∧ w < v.offset) ∨ v.zone = z + 1 := Iff.rfl

/-- The function χ_z X, which steps from 0 to X at the middle column of zone z. -/
def stepAt (z : Zone) (X : Word) (v : Site) : Word := if PastMiddle z v then X else 0

/-- Near zone z, the function χ_z changes only at the middle column of that zone. -/
theorem topRow_eq_step (near : x.dist v < w) : topRow T p v.column =
    stepAt x.zone (entry T x.zone (selected p x.zone)) v + stepAt x.zone (entry T x.zone (selected p x.zone)) v.right := by
  have key : (v.offset = w ∧ v.zone = x.zone ∧ ¬PastMiddle x.zone v ∧ PastMiddle x.zone v.right) ∨
      (v.offset ≠ w ∧ (PastMiddle x.zone v.right ↔ PastMiddle x.zone v)) := by
    have := x.offset_lt; have := v.offset_lt
    have place := Site.coordinates_of_dist (x := x) (y := v) (by omega)
    have right := v.coordinates_right
    simp only [pastMiddle_iff, Fin.ext_iff] at place right ⊢
    obtain h | h | h := place <;> obtain h' | h' := right <;> omega
  obtain ⟨middle, zone, before, after⟩ | ⟨elsewhere, same⟩ := key
  · rw [topRow_column, stepAt, stepAt, ite_eq_left middle, zone, ite_eq_right before, ite_eq_left after, zero_add]
  · simp only [topRow_column, stepAt, ite_eq_right elsewhere, same, ZModModule.add_self]

theorem entry_renumbered (T : Tables) (seed : Seed) (z : Zone) (j : Index) :
    entry (renumbered T seed) z j = entry T z (selected seed.1 z + j) := by
  unfold entry renumbered
  split
  · rw [show (⟨2 * (z.val / 2), by omega⟩ : Zone) = z from Fin.ext (by simp only; omega)]
  · rfl

/-- What a state with index j adds to the identifiers. -/
def indexShift (z : Zone) (j : Index) (v : Site) : Word := if v = topMiddle z then padded j else 0

theorem selected_add_indexShift (p : Site → Word) (z : Zone) (j : Index) :
    selected (p + indexShift z j) z = selected p z + j := by
  funext k
  simp [selected, firstBits, pointer, indexShift, padded]

theorem version_eq (T : Tables) (seed : Seed) (ζ : State) : version T seed ζ =
    Λ (fun v => plantedIds seed v + indexShift ζ.zone ζ.index v) (fun v => plantedPotential seed v +
      firstDigits (v.height / w) (ζ.sum + stepAt ζ.zone (entry (renumbered T seed) ζ.zone ζ.index) v)) 0 := rfl

/-! ## Digits -/

theorem firstDigits_add (n : ℕ) (X Y : Word) : firstDigits n (X + Y) = firstDigits n X + firstDigits n Y := by
  funext k
  by_cases h : k / b < n <;> simp [firstDigits, h]

/-- No digit has been introduced below height w, -/
theorem firstDigits_low {h : ℕ} (low : h < w) (X : Word) : firstDigits (h / w) X = 0 := by
  funext k
  simp [firstDigits, Nat.div_eq_of_lt low]

/-- and at the top all of them have. -/
theorem firstDigits_top (X : Word) : firstDigits (H / w) X = X := by
  have := cylinder_large
  funext k
  rw [H, Nat.mul_div_cancel _ (by omega)]
  exact ite_eq_left (Nat.lt_succ_of_le (Nat.div_le_of_le_mul (k.2.le.trans_eq (by unfold μ; ring))))

end Superquadratic
