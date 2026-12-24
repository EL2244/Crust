import Superquadratic.Geometry
import Superquadratic.Tautologies.Conditions
/-!
# The constraints are unsatisfiable (Lemma 7.2)

Follow the pointers up from the zero tiles at the bottom. They lead to a closed ring of tiles in every row, and its words f
sum to zero. In the top row these words are one entry of each table.
-/
namespace Superquadratic
variable [Parameters] {T : Tables} {S : Bucket → Set Tile}

/-- A tile for each site of row h. Neighbors overlap, and the words f sum to zero. -/
structure ZeroRow (S : Bucket → Set Tile) (h : Fin (H + 1)) (θ : ZMod width → Tile) : Prop where
  stored : ∀ c, ∃ a, θ c ∈ S ⟨⟨c, h⟩, 0, a⟩
  overlap : ∀ c, θ (c + 1) .here = θ c .right
  sum_eq_zero : ∑ c, θ c .here .f = 0

variable (holds : ∀ x a, Conditions T S x a)
include holds

/-- By (Routing), a stored tile lies at its address in every hash table. -/
theorem routed {x : Site} {θ : Tile} (stored : ∃ a, θ ∈ S ⟨x, 0, a⟩) (ℓ : ℕ) (le : ℓ ≤ 14 * μ) :
    θ ∈ S ⟨x, ℓ, address ℓ θ⟩ := by
  have at_address {ℓ a} (le : ℓ ≤ 14 * μ) (h : θ ∈ S ⟨x, ℓ, a⟩) : θ ∈ S ⟨x, ℓ, address ℓ θ⟩ := by
    rwa [(holds x a).at_address ℓ le θ h]
  induction ℓ with
  | zero => exact stored.elim fun _ => at_address le
  | succ ℓ ih => exact ((holds x _).passed_on ℓ le θ (ih (by omega))).elim (at_address le) (at_address le)

/-- (Bottom) gives the first row. -/
theorem exists_zeroRow_bottom : ∃ θ, ZeroRow S 0 θ := by
  choose θ stored here right using fun c => (holds ⟨c, 0⟩ 0).bottom rfl
  exact ⟨θ, fun c => ⟨0, stored c⟩, by simp [here, right], by simp [here]⟩

/-- (Up) gives the tiles of the next row, (Side) makes them overlap, and by (Sum) every word g is added twice. -/
theorem ZeroRow.next {h : Fin H} {θ : ZMod width → Tile} (row : ZeroRow S h.castSucc θ) : ∃ ϑ, ZeroRow S h.succ ϑ := by
  have at_stage c := routed holds (row.stored c)
  choose ϑ stored here right using fun c => (holds _ _).up _ (at_stage c (7 * μ) (by omega))
  have above (c) : Site.up ⟨c, h.castSucc⟩ = ⟨c, h.succ⟩ := Site.ext rfl (Fin.ext (min_eq_left h.isLt))
  refine ⟨ϑ, fun c => ⟨_, above c ▸ stored c⟩, fun c => ?_, ?_⟩
  · rw [here, right]
    refine (holds _ _).side _ (at_stage c _ le_rfl) _ ?_ (row.overlap c)
    rw [address_last _ le_rfl, ← row.overlap, ← address_zero]
    exact at_stage (c + 1) 0 (Nat.zero_le _)
  · calc ∑ c, ϑ c .here .f = ∑ c, (θ c .here .f + θ c .here .g + θ (c + 1) .here .g) :=
          Finset.sum_congr rfl fun c _ => by rw [here, (holds _ _).sum _ (at_stage c 0 (Nat.zero_le _)), row.overlap]
      _ = 0 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, row.sum_eq_zero, zero_add,
            Fintype.sum_equiv (Equiv.addRight 1) (fun c => θ (c + 1) .here .g) (fun c => θ c .here .g) fun _ => rfl,
            ZModModule.add_self]

/-- By (Top), the sum of the top row is a sum of seven entries. -/
theorem ZeroRow.not_legal {θ : ZMod width → Tile} (row : ZeroRow S (Fin.last H) θ) : ¬Legal T := by
  have top c := (holds _ _).top rfl _ (routed holds (row.stored c) 0 (Nat.zero_le _))
  let o (t : Fin 7) : Site := topMiddle ⟨2 * t, by omega⟩
  have zone (t) : (Site.zone ⟨(o t).column, Fin.last H⟩) = ⟨2 * t, by omega⟩ := zone_topMiddle _
  refine fun legal => legal (fun t => firstBits (address 0 (θ (o t).column))) (Eq.trans ?_ row.sum_eq_zero)
  refine Fintype.sum_of_injective (fun t => (o t).column) (fun t t' same => ?_) _ _ (fun c other => ?_) fun t => ?_
  · have := (zone t).symm.trans ((congrArg (fun c => Site.zone ⟨c, Fin.last H⟩) same).trans (zone t'))
    simpa [Fin.ext_iff] using this
  · rw [top, entry]
    split_ifs with middle even
    · refine (other ⟨⟨(Site.zone ⟨c, Fin.last H⟩).val / 2, by omega⟩, ?_⟩).elim
      exact congrArg Site.column ((congrArg topMiddle (Fin.ext (by simp only; omega))).trans middle.symm)
    all_goals rfl
  · rw [top, zone, ite_eq_left (by rfl)]
    simp [entry]

/-- **Lemma 7.2.** If the constraints for all sites and addresses hold, then (Tables) fails. -/
theorem not_legal_of_conditions : ¬Legal T := by
  have rows (h : Fin (H + 1)) : ∃ θ, ZeroRow S h θ := by
    induction h using Fin.induction with
    | zero => exact exists_zeroRow_bottom holds
    | succ h ih => exact ih.elim fun _ row => row.next holds
  exact (rows _).elim fun _ row => row.not_legal holds

end Superquadratic
