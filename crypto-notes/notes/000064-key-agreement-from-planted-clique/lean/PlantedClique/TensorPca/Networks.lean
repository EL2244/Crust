import PlantedClique.Signals.Scrambling
import PlantedClique.Definitions.Tensors

/-!
# The edges of a network

`Network.contraction` is defined as a sum over indices on the legs that agree where legs are joined. This file names the
edges of a network, and rewrites the contraction as a sum over one index for each edge. In that form it is a
`placementSum`, like the count of a pattern, so the lemmas of Part II on such sums apply to it.
-/

noncomputable section

namespace PlantedClique

open Finset

/-- The positions in a tensor of order three and side `m`. -/
abbrev Triple (m : ℕ) := Fin 3 → Fin m

namespace Network

variable {k m : ℕ} (H : Network k)

@[simp] theorem mate_mate (u : Fin k) : H.mate (H.mate u) = u := H.involutive u

theorem mate_lt_iff (u : Fin k) : H.mate u < u ↔ ¬u < H.mate u := by rw [not_lt, (H.mate_ne u).le_iff_lt]

/-- An edge of the cycle is named by the node that it enters, and an edge of the matching by its smaller end. -/
abbrev Edge := Fin k ⊕ {u // u < H.mate u}

/-- The edges on the three legs of the node `u`. -/
def edge (u : Fin k) : Fin 3 → H.Edge :=
  ![.inl u, .inl (H.next u),
    .inr (if first : u < H.mate u then ⟨u, first⟩ else ⟨H.mate u, by rwa [mate_mate, mate_lt_iff]⟩)]

theorem edge_mate (u : Fin k) : H.edge (H.mate u) 2 = H.edge u 2 := by
  by_cases first : u < H.mate u <;> simp [edge, mate_lt_iff, first, -not_lt]

/-- The two legs that an edge joins. -/
def leg : H.Edge × Bool → Fin k × Fin 3
  | (.inl u, false) => (u, 0)
  | (.inl u, true) => (H.next.symm u, 1)
  | (.inr u, false) => (u, 2)
  | (.inr u, true) => (H.mate u, 2)

@[simp] theorem edge_leg : ∀ p, H.edge (H.leg p).1 (H.leg p).2 = p.1
  | (.inl _, false) => rfl
  | (.inl u, true) => congrArg Sum.inl (H.next.apply_symm_apply u)
  | (.inr u, false) => congrArg Sum.inr (dite_eq_left u.2)
  | (.inr u, true) => (H.edge_mate u).trans (congrArg Sum.inr (dite_eq_left u.2))

/-- Every leg is one end of one edge. -/
theorem leg_bijective : Function.Bijective H.leg := by
  constructor
  · rintro ⟨e, b⟩ ⟨e', b'⟩ same
    obtain rfl : e = e' := (H.edge_leg (e, b)).symm.trans (same ▸ H.edge_leg (e', b'))
    obtain u | u := e <;> cases b <;> cases b' <;> simp [leg, H.mate_ne u, (H.mate_ne u).symm] at same ⊢
  · rintro ⟨u, d⟩
    fin_cases d
    · exact ⟨(.inl u, false), rfl⟩
    · exact ⟨(.inl (H.next u), true), by simp [leg]⟩
    by_cases first : u < H.mate u
    · exact ⟨(.inr ⟨u, first⟩, false), rfl⟩
    · exact ⟨(.inr ⟨H.mate u, by rwa [mate_mate, mate_lt_iff]⟩, true), by simp [leg]⟩

theorem exists_leg (e : H.Edge) : ∃ u d, H.edge u d = e := ⟨_, _, H.edge_leg (e, false)⟩

/-- A network has `3 k / 2` edges. -/
theorem card_edge : Fintype.card H.Edge * 2 = k * 3 := by
  simpa only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] using Fintype.card_of_bijective H.leg_bijective

/-- The contraction is a sum of products with one index for each edge, divided by the root of the number of terms. -/
theorem contraction_eq (z : Fin k × Triple m → ℝ) :
    H.contraction z = placementSum H.edge (fun u c => z (u, c)) / √m ^ Fintype.card H.Edge := by
  have edges : (Fintype.card H.Edge : ℝ) * 2 = k * 3 := by exact_mod_cast H.card_edge
  rw [contraction, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast m.cast_nonneg]
  let indices (i : H.Edge → Fin m) (u : Fin k) : Triple m := fun d => i (H.edge u d)
  refine congrArg₂ _ (Fintype.sum_of_injective indices ?_ _ _ ?_ fun i => ?_).symm (congrArg _ (by linarith))
  · exact fun i j same => funext fun e => let ⟨u, d, attached⟩ := H.exists_leg e; attached ▸ congrFun₂ same u d
  · refine fun c other => ite_eq_right fun joined => other ⟨Sum.elim (c · 0) (c · 2), funext₂ fun u d => ?_⟩
    fin_cases d
    · rfl
    · exact (joined u).1.symm
    · by_cases first : u < H.mate u <;> simp [indices, edge, first, ← (joined u).2]
  · exact (ite_eq_left fun u => ⟨rfl, congrArg i (H.edge_mate u).symm⟩).symm

end Network

/-! ## The threshold -/

namespace Pca

/-- The strength `M ^ (1/4)` at which tensor PCA of order three becomes easy. A tensor has `M = m³` entries. -/
def threshold (m : ℕ) : ℝ := (m : ℝ) ^ (3 / 4 : ℝ)

theorem threshold_pos (m : ℕ) [NeZero m] : 0 < threshold m := Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos m)) _

theorem threshold_eq (m : ℕ) : threshold m = √(√m) ^ 3 := by
  norm_num [threshold, Real.sqrt_eq_rpow, ← Real.rpow_mul, ← Real.rpow_mul_natCast]

end Pca

end PlantedClique
