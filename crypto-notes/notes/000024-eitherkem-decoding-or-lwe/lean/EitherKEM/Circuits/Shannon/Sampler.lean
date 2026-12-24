import EitherKEM.Circuits.Shannon.Basic
/-!
# ShannonKEM's sampler

A secret vector is given by ranks: draw `j` picks the position with the rank `r j` among those that are still free.
We turn the ranks into positions. The vector is then a sum of `t` unit vectors, so that its product with a matrix needs
only `t` columns.
-/
noncomputable section
namespace EitherKEM.Circuits.Shannon
open Sum ShannonKEM.Slots
open Complexity (F2 HasCirc IsProj num bin)
open ShannonKEM (Bit Bits bitAt)
open ShannonKEM.Scheme (vectorOfRanks)
variable {α : Type} [Wired α] {a b k n s t : ℕ}

/-! ## From ranks to positions -/

/-- The position that has the rank `i` among those that are free after `j` draws. -/
def freePosition (r : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, i => i
  | j + 1, i => freePosition r j (if i < r j then i else i + 1)

theorem freePosition_le (r : ℕ → ℕ) (j i : ℕ) : freePosition r j i ≤ i + j := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih => exact (ih _).trans (by split_ifs <;> omega)

theorem freePosition_congr {r r' : ℕ → ℕ} (j : ℕ) (same : ∀ l < j, r l = r' l) :
    freePosition r j = freePosition r' j := by
  induction j with
  | zero => rfl
  | succ j ih => funext i; rw [freePosition, ih fun l _ => same l (by omega), same j j.lt_succ_self, freePosition]

/-- The vector with a one in position `p`. -/
def unitVector (p : ℕ) : Bits (Fin k ⊕ Fin k) := fun c => if p = finSumFinEquiv c then 1 else 0

private def places (k : ℕ) : List (Fin k ⊕ Fin k) := .ofFn finSumFinEquiv.symm

private theorem places_eq : (List.finRange k).map inl ++ (List.finRange k).map inr = places k := by
  rw [← List.ofFn_eq_map, ← List.ofFn_eq_map, ← List.ofFn_fin_append]
  rfl

private theorem places_nodup : (places k).Nodup := List.nodup_ofFn.2 (Equiv.injective _)

private theorem places_at (p : ℕ) (c : Fin k ⊕ Fin k) : (places k)[p]? = some c ↔ p = finSumFinEquiv c := by
  simp +contextual [places, Equiv.symm_apply_eq, Fin.ext_iff]

private theorem filter_ne_entry {β : Type} [DecidableEq β] {l : List β} (distinct : l.Nodup) (r : ℕ) :
    l.filter (fun c => l[r]? ≠ some c) = l.eraseIdx r := by
  rcases lt_or_ge r l.length with inside | outside
  · rw [← distinct.erase_getElem r inside, distinct.erase_eq_filter]
    exact List.filter_congr fun c _ => by grind
  · simp [outside, List.eraseIdx_of_length_le]

variable {r : ℕ → ℕ}

private theorem draw {j : ℕ} (small : r j < k + k - j) (c : Fin k ⊕ Fin k) : vectorOfRanks r (j + 1) c =
    if ((places k).filter (vectorOfRanks r j · = 0))[r j]? = some c then 1 else vectorOfRanks r j c := by
  rw [vectorOfRanks, Nat.mod_eq_of_lt small, places_eq]

private theorem free_at (j : ℕ) (small : ∀ i < j, r i < k + k - i) (i : ℕ) :
    ((places k).filter (vectorOfRanks r j · = 0))[i]? = (places k)[freePosition r j i]? := by
  induction j generalizing i with
  | zero => exact congrArg (·[i]?) (List.filter_eq_self.2 fun _ _ => decide_eq_true rfl)
  | succ j ih =>
    have taken : (places k).filter (vectorOfRanks r (j + 1) · = 0) =
        ((places k).filter (vectorOfRanks r j · = 0)).eraseIdx (r j) := by
      rw [← filter_ne_entry (places_nodup.filter _), List.filter_filter]
      refine List.filter_congr fun c _ => ?_
      rw [draw (small j j.lt_succ_self)]
      split_ifs with picked <;> simp [picked]
    rw [freePosition, ← ih fun i earlier => small i (by omega), taken, List.getElem?_eraseIdx]
    split_ifs <;> rfl

theorem vectorOfRanks_eq_sum (t : ℕ) (small : ∀ j < t, r j < k + k - j) :
    (vectorOfRanks r t : Bits (Fin k ⊕ Fin k)) = ∑ j : Fin t, unitVector (freePosition r j (r j)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have earlier (j : ℕ) (h : j < t) := small j (by omega)
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ← ih earlier]
    funext c
    simp only [Pi.add_apply, unitVector, ← places_at, ← free_at t earlier, draw (small t t.lt_succ_self)]
    split_ifs with picked
    · rw [of_decide_eq_true (List.mem_filter.1 (List.mem_of_getElem? picked)).2, zero_add]
    · rw [add_zero]

/-! ## Circuits -/

theorem hasNumber_skip {f g : α → ℕ} (hf : HasNumber b f s) (hg : HasNumber b g t) :
    HasNumber (b + 1) (fun x => if f x < g x then f x else f x + 1) (s + t + 12 * (b + 1)) := by
  have stored := IsProj.id (α := (Fin b → F2) × (Fin b → F2))
  have next := ((HasNumber.wires stored.fst).widen (b + 1)).add (.const (Nat.one_lt_two_pow b.succ_ne_zero))
  have either := (Decides.of_decide (Complexity.hasCirc_num_lt b)).ite
    ((HasNumber.wires stored.fst).widen (b + 1)).circuit (next.mod_pow (b + 1)).circuit
  refine ⟨fun x => by have := hf.lt x; split_ifs <;> omega,
    ((either.comp (hf.circuit.prodMk hg.circuit)).mono (by simp; omega)).congr fun x => ?_⟩
  simp only [hf.num_bin, hg.num_bin, Complexity.bin_mod, apply_ite (bin (b + 1))]

theorem hasNumber_freePosition {r : α → ℕ → ℕ} {i : α → ℕ} (j : ℕ) (hr : ∀ l < j, HasNumber b (r · l) 0)
    (hi : HasNumber b i s) : HasNumber (b + j) (fun x => freePosition (r x) j (i x)) (s + j * (12 * (b + j))) := by
  induction j generalizing i b s with
  | zero => exact hi.weaken le_rfl (by omega) fun _ => rfl
  | succ j ih =>
    refine (ih (fun l earlier => (hr l (by omega)).widen (b + 1)) (hasNumber_skip hi (hr j j.lt_succ_self))).weaken
      (by omega) ?_ fun _ => rfl
    rw [show b + 1 + j = b + (j + 1) by omega, Nat.succ_mul j]
    omega

theorem hasNumber_left {f : α → ℕ} (h : HasNumber a f 0) (short : n < 2 ^ 19) (i : ℕ) :
    HasNumber a (fun x => left a n (f x) i) (i * (19 * (6 * a + 1))) := by
  induction i with
  | zero => exact h.weaken le_rfl (Nat.zero_le _) fun _ => rfl
  | succ i ih =>
    exact ((ih.mul (.const (b := 19) (c := n - i) (by omega))).mod_pow a).weaken le_rfl (Nat.succ_mul i _).ge
      fun _ => rfl

theorem rank_lt (S : ℕ → Bit) {j : ℕ} (short : n < 2 ^ 19) (early : j < n) : rank n t S j < n - j :=
  have fraction := hasNumber_left (hasNumber_toNumber (fun c => .const (S (512 * groupOf t j + c))) _)
    ((Nat.sub_le _ _).trans_lt short) _
  Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right (fraction.lt ()) (by omega))

/-- A rank takes at most 16 products of a fraction of at most 1024 bits. -/
theorem hasNumber_rank {S : α → ℕ → Bit} (h : ∀ p, IsProj (S · p)) (short : n < 2 ^ 19) (j : Fin t) :
    HasNumber 19 (fun x => rank n t (S x) j) (2 ^ 21) := by
  have few : j - 8 * groupOf t j ≤ 15 := by unfold groupOf; omega
  have narrow : 19 * (6 * bitsOf t (groupOf t j) + 1) ≤ 2 ^ 17 := by unfold bitsOf; split_ifs <;> omega
  have fraction := hasNumber_left (hasNumber_toNumber (fun c => h (512 * groupOf t j + c)) (bitsOf t (groupOf t j)))
    (show n - 8 * groupOf t j < 2 ^ 19 by omega) (j - 8 * groupOf t j)
  exact ((fraction.mul (.const (b := 19) (c := n - j) (by omega))).div_pow _ 19 le_rfl).weaken le_rfl
    (by have := Nat.mul_le_mul few narrow; omega) fun _ => rfl

/-- The ranks are computed once, and each position reads them from a table. -/
theorem hasCirc_positions {r : α → ℕ → ℕ} (ranks : ∀ j : Fin t, HasNumber b (r · j) s) :
    HasCirc (fun x (j : Fin t) => bin b (freePosition (r x) j (r x j))) (t * (s + t * (12 * (b + t)))) := by
  let read (T : Fin t → Fin b → F2) (j : ℕ) := if h : j < t then num (T ⟨j, h⟩) else 0
  have stored (j : ℕ) (early : j < t) : HasNumber b (read · j) 0 :=
    (HasNumber.wires (isProj_at .id ⟨j, early⟩)).weaken le_rfl le_rfl fun _ => dite_eq_left early
  have position (j : Fin t) : HasNumber (b + t) (fun T => freePosition (read T) j (read T j)) (t * (12 * (b + t))) :=
    (hasNumber_freePosition j (fun l _ => stored l (by omega)) (stored j j.2)).weaken (by omega)
      ((Nat.zero_add _).trans_le (Nat.mul_le_mul j.2.le (by omega))) fun _ => rfl
  have circuit := (HasCirc.pi_const fun j => ((position j).mod_pow b).circuit).comp
    (HasCirc.pi_const fun j => (ranks j).circuit)
  refine (circuit.mono (by rw [Fintype.card_fin, add_comm, ← Nat.mul_add])).congr fun x => funext fun j => ?_
  have same (l : ℕ) (early : l < t) : read (fun j => bin b (r x j)) l = r x l :=
    (dite_eq_left early).trans ((ranks ⟨l, early⟩).num_bin x)
  rw [Complexity.bin_mod, same j j.2, freePosition_congr j fun l _ => same l (by omega)]

/-- **The sampler.** A circuit computes the positions of the ones in a secret vector. -/
theorem exists_positions {ℓ : ℕ} (sizes : k + k < 2 ^ 19 ∧ t ≤ k + k) (i : Fin ℓ) :
    ∃ positions : Bits (Fin (64 * (ℓ * t))) → Fin t → Fin 19 → F2,
      HasCirc positions (t * (2 ^ 21 + t * (12 * (19 + t)))) ∧
      ∀ x, sampleVectors k ℓ t x i = ∑ j, unitVector (num (positions x j)) := by
  refine ⟨_, hasCirc_positions (hasNumber_rank (fun c => isProj_bitAt .id (64 * (i * t) + c)) sizes.1), fun x => ?_⟩
  have small (j : ℕ) (early : j < t) :=
    rank_lt (t := t) (fun c => bitAt x (64 * (i * t) + c)) sizes.1 (early.trans_le sizes.2)
  refine (vectorOfRanks_eq_sum t small).trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [Complexity.num_bin ((freePosition_le ..).trans_lt ((Nat.add_lt_of_lt_sub (small j j.2)).trans sizes.1))]

theorem hasCirc_sum_unitVectors (k t : ℕ) :
    HasCirc (fun p : Fin t → Fin 19 → F2 => ∑ j, unitVector (k := k) (num (p j))) (t * (40 * k)) := by
  have unit (j : Fin t) : HasCirc (fun p : Fin t → Fin 19 → F2 => unitVector (k := k) (num (p j))) _ :=
    .pi_const fun _ => Complexity.hasCirc_decide.1 ((HasNumber.wires (isProj_at .id j)).eq_const _).circuit
  exact (HasCirc.sum _ fun j _ => unit j).mono (Nat.mul_le_mul (by simp) (by simp; omega))

theorem hasCirc_sampleVectors (ℓ : ℕ) (sizes : k + k < 2 ^ 19 ∧ t ≤ k + k) :
    HasCirc (sampleVectors k ℓ t) (ℓ * (t * (40 * k) + t * (2 ^ 21 + t * (12 * (19 + t))))) := by
  refine (HasCirc.pi_const fun i => ?_).mono (Nat.mul_le_mul_right _ (Fintype.card_fin ℓ).le)
  obtain ⟨positions, circuit, sparse⟩ := exists_positions sizes i
  exact ((hasCirc_sum_unitVectors k t).comp circuit).congr sparse

end EitherKEM.Circuits.Shannon
