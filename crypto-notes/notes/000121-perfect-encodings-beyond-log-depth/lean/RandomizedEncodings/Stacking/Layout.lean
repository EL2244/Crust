import RandomizedEncodings.Stacking.Design
import Shared.Complexity.Math.F2

/-!
# The layout of the tables in a cube (Section 8.2)

Tables of arity `b` are laid in a cube of dimension `4 b²`. A direction is a set of `b` of the coordinates. A table lies
along its direction, and the coordinates across the direction say which copy it belongs to. In each direction a
fraction `2 ^ -k` of the copies is opened. The directions come from the weak design, so that this fraction can include
every copy that meets a wanted entry of another direction.
-/

noncomputable section

namespace RandomizedEncodings.Stacking

open Complexity Finset

/-- The coordinates of the cube. -/
abbrev Position (b : ℕ) : Type := Fin b × Fin (2 * 2 * b)

theorem card_position (b : ℕ) : Nat.card (Position b) = 4 * b ^ 2 := by
  rw [Nat.card_prod, Nat.card_fin, Nat.card_fin]
  ring

/-- A layout for tables of arity `b`, in which one copy in `2 ^ k` is opened, as seen from the address `0`. -/
structure Layout (b k : ℕ) where
  (dirs rest opened closed : ℕ)
  /-- Each direction splits the coordinates into those along it and those across it. -/
  split : Fin dirs → Fin b ⊕ Fin rest ≃ Position b
  /-- Each direction has opened and closed copies. -/
  offset : Fin dirs → Fin opened ⊕ Fin closed ≃ (Fin rest → F2)
  /-- In a cell that holds a wanted entry of one direction, the entry of any other direction is of an opened copy. -/
  opens : ∀ i i', i' ≠ i → ∀ s : Position b → F2, (∀ l, s (split i' (.inl l)) = 0) →
    ∃ o, offset i (.inl o) = fun l => s (split i (.inr l))
  dirs_eq : 2 ^ k * (2 * dirs) = 2 ^ b
  opened_eq : 2 ^ k * opened = 2 ^ rest

/-- An injection extends to a bijection from a sum of the right size. -/
theorem exists_sumEquiv {α γ : Type} (β : Type) [Finite α] [Finite β] [Finite γ] {f : α → γ}
    (hf : Function.Injective f) (h : Nat.card α + Nat.card β = Nat.card γ) :
    ∃ e : α ⊕ β ≃ γ, ∀ a, e (.inl a) = f a := by
  obtain ⟨e⟩ := Finite.card_eq.1 (Nat.card_sum.trans h)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair _ f (e.injective.comp Sum.inl_injective) hf
  exact ⟨e.trans σ, hσ⟩

/-- The vectors that vanish on `T`. -/
def vanishing {n : ℕ} (T : Finset (Fin n)) : Finset (Fin n → F2) :=
  Fintype.piFinset fun l => if l ∈ T then {0} else univ

theorem card_vanishing {n : ℕ} (T : Finset (Fin n)) : 2 ^ #T * #(vanishing T) = 2 ^ n := by
  simp [vanishing, apply_ite card, prod_ite, filter_notMem_eq_sdiff, ← compl_eq_univ_sdiff, ← pow_add]

/-- The copies of the direction `u` that meet a wanted entry of the direction `u'` are a fraction `2 ^ -b` of all,
times 2 for each coordinate that the directions share. -/
theorem exists_meeting {b rest : ℕ} (u u' : Fin b → Fin (2 * 2 * b)) (e : Fin b ⊕ Fin rest ≃ Position b)
    (he : ∀ l, e (.inl l) = (l, u l)) :
    ∃ Z : Finset (Fin rest → F2), 2 ^ b * #Z ≤ 2 ^ #{l | u l = u' l} * 2 ^ rest ∧
      ∀ s : Position b → F2, (∀ l, s (l, u' l) = 0) → (fun l => s (e (.inr l))) ∈ Z := by
  let T : Finset (Fin rest) := {l | ∃ l', e (.inr l) = (l', u' l')}
  have differ : ({l | u l = u' l} : Finset (Fin b))ᶜ ⊆ T.image fun l => (e (.inr l)).1 := fun l hl => by
    obtain ⟨l' | l', h⟩ := e.surjective (l, u' l)
    · rw [he, Prod.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      simp [h] at hl
    · exact mem_image.2 ⟨l', mem_filter.2 ⟨mem_univ _, l, h⟩, by rw [h]⟩
  have hT := (card_le_card differ).trans card_image_le
  rw [card_compl, Fintype.card_fin] at hT
  refine ⟨vanishing T, ?_, fun s hs => Fintype.mem_piFinset.2 fun l => ?_⟩
  · rw [← card_vanishing T, ← mul_assoc, ← pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (by omega))
  · split_ifs with hl
    · obtain ⟨l', h⟩ := (mem_filter.1 hl).2
      rw [h, hs, mem_singleton]
    · exact mem_univ _

theorem nonempty_layout {b k : ℕ} (hk : k < b) : Nonempty (Layout b k) := by
  obtain ⟨rest, hrest, hkr⟩ : ∃ rest, b + rest = 4 * b ^ 2 ∧ k ≤ rest := by
    have : b ≤ b ^ 2 := Nat.le_self_pow two_ne_zero b
    exact ⟨4 * b ^ 2 - b, by omega, by omega⟩
  obtain ⟨opened, hopened⟩ := pow_dvd_pow 2 hkr
  obtain ⟨dirs, hdirs⟩ := pow_dvd_pow 2 (Nat.succ_le_of_lt hk)
  rw [pow_succ, mul_assoc] at hdirs
  obtain ⟨I, hI⟩ := exists_design 2 b dirs one_le_two (by omega)
  choose split hsplit using fun i => exists_sumEquiv (Fin rest) (f := fun l => ((l, I i l) : Position b))
    (fun _ _ h => congrArg Prod.fst h) (by rw [card_position, Nat.card_fin, Nat.card_fin, hrest])
  choose Z hZ meets using fun i i' => exists_meeting (I i) (I i') (split i) (hsplit i)
  have few (i : Fin dirs) : #((univ.erase i).biUnion (Z i)) ≤ opened := by
    refine card_biUnion_le.trans (Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos b))
    calc 2 ^ b * ∑ i' ∈ univ.erase i, #(Z i i')
        ≤ (∑ i' ∈ univ.erase i, 2 ^ #{l | I i l = I i' l}) * 2 ^ rest := by
          rw [mul_sum, sum_mul]
          exact sum_le_sum fun i' _ => hZ i i'
      _ ≤ 2 * dirs * 2 ^ rest := Nat.mul_le_mul_right _ (hI i)
      _ = 2 ^ b * opened := by rw [hdirs, hopened]; ring
  have fits : opened ≤ 2 ^ rest := hopened ▸ Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k)
  choose O hO hcard using fun i => exists_superset_card_eq (few i) (by simpa using fits)
  let number (i : Fin dirs) : O i ≃ Fin opened := equivFinOfCardEq (hcard i)
  choose offset hoffset using fun i => exists_sumEquiv (Fin (2 ^ rest - opened)) (f := fun o => ((number i).symm o).1)
    (Subtype.val_injective.comp (number i).symm.injective) (by simp; omega)
  refine ⟨⟨dirs, rest, opened, _, split, offset, fun i i' hi s hs => ?_, hdirs.symm, hopened.symm⟩⟩
  have h := hO i (mem_biUnion.2 ⟨i', by simpa using hi, meets i i' s fun l => hsplit i' l ▸ hs l⟩)
  exact ⟨number i ⟨_, h⟩, by rw [hoffset, Equiv.symm_apply_apply]⟩

namespace Layout

variable {b k : ℕ} (L : Layout b k) {α : Type}

theorem dirs_pos : 0 < L.dirs := Nat.pos_of_ne_zero fun h => by simpa [h] using L.dirs_eq.symm

theorem opened_pos : 0 < L.opened := Nat.pos_of_ne_zero fun h => by simpa [h] using L.opened_eq.symm

theorem add_rest : b + L.rest = 4 * b ^ 2 := by
  rw [← card_position, ← Nat.card_congr (L.split ⟨0, L.dirs_pos⟩), Nat.card_sum, Nat.card_fin, Nat.card_fin]

theorem opened_add_closed : L.opened + L.closed = 2 ^ L.rest := by
  simpa using Nat.card_congr (L.offset ⟨0, L.dirs_pos⟩)

/-- The number of cells of the cube. -/
theorem cube_eq : 2 ^ Nat.card (Position b) = 2 ^ k * 2 ^ k * (2 * L.dirs * L.opened) := by
  rw [card_position, ← L.add_rest, pow_add, ← L.dirs_eq, ← L.opened_eq]
  ring

/-- The coordinates of `c` along the direction `i`. -/
def along (i : Fin L.dirs) (c : Position b → α) : Fin b → α := fun l => c (L.split i (.inl l))

/-- The coordinates of `c` across the direction `i`. -/
def across (i : Fin L.dirs) (c : Position b → α) : Fin L.rest → α := fun l => c (L.split i (.inr l))

/-- The point with given coordinates along and across the direction `i`. -/
def join (i : Fin L.dirs) (c : Fin b → α) (ζ : Fin L.rest → α) : Position b → α :=
  fun l => Sum.elim c ζ ((L.split i).symm l)

@[simp] theorem along_join (i : Fin L.dirs) (c : Fin b → α) (ζ : Fin L.rest → α) : L.along i (L.join i c ζ) = c :=
  funext fun l => by simp [along, join]

@[simp] theorem across_join (i : Fin L.dirs) (c : Fin b → α) (ζ : Fin L.rest → α) : L.across i (L.join i c ζ) = ζ :=
  funext fun l => by simp [across, join]

/-- There is one useful cell for each closed copy. -/
abbrev Useful : Type := Fin L.dirs × Fin L.closed

/-- The useful cell of a closed copy is the one that holds its wanted entry. These cells form the paper's set `R`. -/
def spot (σ : L.Useful) : Position b → F2 := L.join σ.1 0 (L.offset σ.1 (.inr σ.2))

/-- **Lemma 8.7.** All other entries in a useful cell belong to opened copies, -/
theorem exists_meet (σ : L.Useful) (i : Fin L.dirs) : ∃ o, i ≠ σ.1 → L.offset i (.inl o) = L.across i (L.spot σ) := by
  by_cases h : i = σ.1
  · exact ⟨⟨0, L.opened_pos⟩, fun h' => (h' h).elim⟩
  · obtain ⟨o, ho⟩ := L.opens i σ.1 (Ne.symm h) (L.spot σ) (congrFun (L.along_join σ.1 0 _))
    exact ⟨o, fun _ => ho⟩

/-- and none of them is the wanted entry of its copy. -/
theorem along_spot_ne_zero (σ : L.Useful) {i : Fin L.dirs} (hi : i ≠ σ.1) : L.along i (L.spot σ) ≠ 0 := fun h => by
  obtain ⟨o, ho⟩ := L.opens σ.1 i hi (L.spot σ) (congrFun h)
  exact Sum.inl_ne_inr ((L.offset σ.1).injective (ho.trans (L.across_join σ.1 0 _)))

end Layout

end RandomizedEncodings.Stacking
