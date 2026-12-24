import ConcreteGap.Protocol.Defs
import Shared.LinearAlgebra.Subspaces

/-!
# What is known about a bucket

An affine map that is known at some points is known on their affine hull, and is still completely free anywhere else.
-/

namespace ConcreteGap
open Complexity Finset

section Lists
variable {V W : Type} [Add V] [Add W] {H : List V} {w x : V}

theorem mem_joinHull_of_mem (h : x ∈ H) : x ∈ joinHull H w := by
  cases H with
  | nil => cases h
  | cons u H => exact List.mem_append_left _ h

/-- The hull lies in every affine space that contains its generators. -/
theorem joinHull_induction {P : V → Prop} (closed : ∀ x y z, P x → P y → P z → P (x + y + z)) (old : ∀ x ∈ H, P x)
    (new : P w) : ∀ x ∈ joinHull H w, P x := by
  cases H with
  | nil => simpa [joinHull]
  | cons u H =>
    exact List.forall_mem_append.2 ⟨old, List.forall_mem_map.2 fun x hx => closed _ _ _ (old x hx) (old u (by simp)) new⟩

theorem map_joinHull {f : V → W} (hf : IsAffineMap f) : (joinHull H w).map f = joinHull (H.map f) (f w) := by
  cases H <;> simp [joinHull, hf _]

theorem length_joinHull : (joinHull H w).length = max 1 (2 * H.length) := by
  cases H <;> simp [joinHull]; omega

/-- The members of the list form an affine space. -/
def IsFlat (H : List V) : Prop := ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x + y + z ∈ H

end Lists

section Points
variable {a : ℕ} {H : List (Point a)} {w x : Point a}

theorem self_mem_joinHull : w ∈ joinHull H w := by
  cases H with
  | nil => simp [joinHull]
  | cons u H => exact List.mem_append_right _ (List.mem_map.2 ⟨u, by simp, by rw [ZModModule.add_self, zero_add]⟩)

theorem IsFlat.joinHull (flat : IsFlat H) (w : Point a) : IsFlat (joinHull H w) := by
  cases H with
  | nil => simp [ConcreteGap.joinHull, IsFlat, ZModModule.add_self]
  | cons u H =>
    have mem (x) : x ∈ ConcreteGap.joinHull (u :: H) w ↔ ∃ y ∈ u :: H, ∃ b : F2, y + b • (u + w) = x := by
      have either (P : F2 → Prop) : (∃ b, P b) ↔ P 0 ∨ P 1 := Fin.exists_fin_two
      simp only [ConcreteGap.joinHull, List.mem_append, List.mem_map, either, zero_smul, one_smul, add_zero, add_assoc,
        and_or_left, exists_or, exists_eq_right]
    simp only [IsFlat, mem]
    rintro _ ⟨x, hx, b, rfl⟩ _ ⟨y, hy, c, rfl⟩ _ ⟨z, hz, d, rfl⟩
    exact ⟨_, flat x hx y hy z hz, b + c + d, by simp only [add_smul]; abel⟩

/-- An affine form that vanishes on an affine space is free at any other point. -/
theorem IsFlat.exists_form (flat : IsFlat H) (hx : x ∉ H) :
    ∃ (φ : Point a) (b : F2), (∀ y ∈ H, φ ⬝ᵥ y + b = 0) ∧ φ ⬝ᵥ x + b = 1 := by
  rcases H.eq_nil_or_concat with rfl | ⟨H', u, h⟩
  · exact ⟨0, 1, by simp⟩
  let space : AffineSubspace F2 (Point a) := ⟨{y | y ∈ H}, fun b x y z hx hy hz => by
    rcases F2.eq_zero_or_one b with rfl | rfl
    · rwa [zero_smul, zero_vadd]
    · rw [one_smul, vsub_eq_sub, ZModModule.sub_eq_add]; exact flat x hx y hy z hz⟩
  have mem (y) : y - u ∈ space.direction ↔ y ∈ H := space.vsub_right_mem_direction_iff_mem (show u ∈ H by simp [h]) y
  obtain ⟨φ, perp, one⟩ := space.direction.exists_mem_perp_dotProduct_eq_one ((mem x).not.2 hx)
  refine ⟨φ, φ ⬝ᵥ -u, fun y hy => ?_, ?_⟩ <;> rw [← dotProduct_add, ← sub_eq_add_neg, dotProduct_comm]
  exacts [Submodule.mem_perp.1 perp _ ((mem y).2 hy), one]

/-- Any two points outside an affine space are exchanged by an affine involution that fixes the space. -/
theorem IsFlat.exists_swap (flat : IsFlat H) (hx : x ∉ H) (hw : w ∉ H) :
    ∃ τ : Point a → Point a, IsAffineMap τ ∧ τ.Involutive ∧ (∀ y ∈ H, τ y = y) ∧ τ x = w := by
  obtain ⟨φ, b, zero, at_x, at_w⟩ :
      ∃ (φ : Point a) (b : F2), (∀ y ∈ H, φ ⬝ᵥ y + b = 0) ∧ φ ⬝ᵥ x + b = 1 ∧ φ ⬝ᵥ w + b = 1 := by
    obtain ⟨φ, b, zero, one⟩ := flat.exists_form hx
    obtain ⟨φ', b', zero', one'⟩ := flat.exists_form hw
    rcases (F2.eq_zero_or_one (φ ⬝ᵥ w + b)).symm with h | h
    · exact ⟨φ, b, zero, one, h⟩
    rcases (F2.eq_zero_or_one (φ' ⬝ᵥ x + b')).symm with h' | h'
    · exact ⟨φ', b', zero', h', one'⟩
    refine ⟨φ + φ', b + b', fun y hy => ?_, ?_, ?_⟩ <;> rw [add_dotProduct]
    · linear_combination zero y hy + zero' y hy
    · linear_combination one + h'
    · linear_combination h + one'
  have two : (2 : F2) = 0 := rfl
  have along : φ ⬝ᵥ (x + w) = 0 := by rw [dotProduct_add]; linear_combination at_x + at_w + (1 - b) * two
  refine ⟨fun y => y + (φ ⬝ᵥ y + b) • (x + w), fun y y' y'' => funext fun i => ?_, fun y => ?_, fun y hy => ?_, ?_⟩
  · simp only [dotProduct_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -(b * (x i + w i)) * two
  · dsimp only
    rw [dotProduct_add, dotProduct_smul, along, smul_zero, add_zero, add_assoc, ZModModule.add_self, add_zero]
  · simp only [zero y hy, zero_smul, add_zero]
  · simp only [at_x, one_smul, ← add_assoc, ZModModule.add_self, zero_add]

end Points

namespace Layout
variable (L : Layout) (c : Conversation) (y : List F2) (β : ℕ)

/-- The affine hull of all tiles that were named in a bucket before stage `j`. -/
def spanned : (j : ℕ) → List (Point L.a)
  | 0 => []
  | j + 1 => if L.word j = y then joinHull (spanned j) (L.tile (c j β)) else spanned j

/-- The tiles of the known pairs. -/
def knownTiles (j : ℕ) : List (Point L.a) := (L.known c y β j).map Prod.snd

/-- The number of visits that a bucket of the class `y` has had before stage `j`. -/
def earlierVisits : ℕ → ℕ
  | 0 => 0
  | j + 1 => if L.word j = y then earlierVisits j + 1 else earlierVisits j

/-- The size of the hull of that many points. -/
def hullSize (j : ℕ) : ℕ := 2 ^ L.earlierVisits y j / 2

theorem knownTiles_succ (j : ℕ) : L.knownTiles c y β (j + 1) =
    if L.word j = y ∧ IsNew (L.known c y β j) (L.position (c j β), L.tile (c j β))
    then joinHull (L.knownTiles c y β j) (L.tile (c j β)) else L.knownTiles c y β j := by
  rw [knownTiles, known, apply_ite (List.map Prod.snd), map_joinHull fun _ _ _ => rfl]; rfl

theorem isFlat_knownTiles (j : ℕ) : IsFlat (L.knownTiles c y β j) := by
  induction j with
  | zero => exact nofun
  | succ j ih => rw [knownTiles_succ]; split_ifs; exacts [ih.joinHull _, ih]

theorem isFlat_spanned (j : ℕ) : IsFlat (L.spanned c y β j) := by
  induction j with
  | zero => exact nofun
  | succ j ih => rw [spanned]; split_ifs; exacts [ih.joinHull _, ih]

theorem hullSize_succ (j : ℕ) :
    L.hullSize y (j + 1) = if L.word j = y then max 1 (2 * L.hullSize y j) else L.hullSize y j := by
  simp only [hullSize, earlierVisits]
  split_ifs
  · rcases L.earlierVisits y j with _ | n
    · rfl
    · have := n.two_pow_pos
      rw [pow_succ, pow_succ]; omega
  · rfl

theorem length_spanned (j : ℕ) : (L.spanned c y β j).length = L.hullSize y j := by
  induction j with
  | zero => simp [spanned, hullSize, earlierVisits]
  | succ j ih => rw [spanned, hullSize_succ, apply_ite List.length, length_joinHull, ih]

theorem length_known_le (j : ℕ) : (L.known c y β j).length ≤ L.hullSize y j := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih => rw [known, hullSize_succ, apply_ite List.length, length_joinHull]; grind

/-- The hull of all named tiles contains that of the regular visits. -/
theorem knownTiles_subset_spanned (j : ℕ) : ∀ x ∈ L.knownTiles c y β j, x ∈ L.spanned c y β j := by
  induction j with
  | zero => exact nofun
  | succ j ih =>
    rw [knownTiles_succ, spanned]
    split
    · next new =>
      rw [ite_eq_left new.1]
      exact joinHull_induction (fun _ _ _ h h' h'' => (L.isFlat_spanned c y β j).joinHull _ _ h _ h' _ h'')
        (fun x hx => mem_joinHull_of_mem (ih x hx)) self_mem_joinHull
    · split_ifs
      exacts [fun x hx => mem_joinHull_of_mem (ih x hx), ih]

variable {L c y β} {j k : ℕ}

theorem tile_mem_spanned (h : k < j) : L.tile (c k β) ∈ L.spanned c (L.word k) β j := by
  induction h with
  | refl => rw [spanned, ite_eq_left rfl]; exact self_mem_joinHull
  | step _ ih => rw [spanned]; split_ifs; exacts [mem_joinHull_of_mem ih, ih]

theorem Regular.tile_mem (regular : L.Regular c k β (c k β)) (h : k < j) :
    L.tile (c k β) ∈ L.knownTiles c (L.word k) β j := by
  induction h with
  | refl => rw [knownTiles_succ, ite_eq_left ⟨rfl, regular⟩]; exact self_mem_joinHull
  | step _ ih => rw [knownTiles_succ]; split_ifs; exacts [mem_joinHull_of_mem ih, ih]

theorem Regular.tile_notMem {v : Talk} (regular : L.Regular c j β v) : L.tile v ∉ L.knownTiles c (L.word j) β j :=
  fun h => let ⟨w, hw, same⟩ := List.mem_map.1 h; (regular w hw).2 same

end Layout
end ConcreteGap
