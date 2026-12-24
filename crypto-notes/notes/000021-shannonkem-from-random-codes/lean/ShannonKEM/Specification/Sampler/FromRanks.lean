import ShannonKEM.GeneralForm.Channel
import ShannonKEM.Background.ReadingOrder
/-! This file defines `NearlyUniform ρ φ`, which says that the distribution of `φ` on a uniform
input is at most `ρ` times the uniform distribution, and shows that `l` independent copies of such a
map satisfy it with `ρ ^ l`. For the sampler of secret vectors, it proves that `vectorOfRanks d j`
has exactly `j` ones if `j` is at most the number of positions (`pick_wt`), and that it depends only
on the first `j` ranks in `d` (`pick_congr`). It also shows that the number read from `n` bits is
less than `2 ^ n` and determines those bits. -/
noncomputable section
namespace ShannonKEM.Scheme
open Classical Counting Sum Basic
variable {a b t l J r top : ℕ} {α β X Y : Type} {ρ c : ℚ}
/-- On a uniform input, `φ` takes no value more than `ρ` times as often as the uniform distribution
does. -/
def NearlyUniform (ρ : ℚ) (φ : α → β) : Prop := ∀ f : β → ℚ, (∀ b, 0 ≤ f b) → (avg fun a => f (φ a)) ≤ ρ * avg f
/-- For independent copies the factors multiply. -/
theorem NearlyUniform.pi [Finite α] [Finite β] {φ : α → β} (h : NearlyUniform ρ φ) (ρ0 : 0 ≤ ρ) : ∀ l, NearlyUniform (ρ ^ l) fun (G : Fin l → α) i => φ (G i)
  | 0 => fun f _ => by rw [avg_nil _ Fin.elim0, avg_nil f fun i => φ i.elim0, pow_zero, one_mul]
  | l + 1 => fun f q => by
    rw [avg_cons, avg_cons f, pow_succ, Rat.mul_assoc, ← avg_mul ρ]
    refine Rat.le_trans (avg_le fun G => ?_) (h.pi ρ0 l (fun G => ρ * avg fun y => f (Matrix.vecCons y G)) fun G => Rat.mul_nonneg ρ0 (avg_nonneg fun _ => q _))
    simp only [cons_map]
    exact h (fun y => f (Matrix.vecCons y fun i => φ (G i))) fun _ => q _
theorem num_lt : ∀ (n : ℕ) (x : ℕ → Bit), toNumber x n < 2 ^ n
  | 0, _ => Nat.one_pos
  | n + 1, x => by have := num_lt n fun i => x (i + 1); have := (x 0).val_lt; rw [toNumber_succ, Nat.pow_succ]; omega
/-- Two strings write the same number exactly if they agree in the bits that are read. -/
theorem num_inj : ∀ (n : ℕ) (x y : ℕ → Bit), toNumber x n = toNumber y n ↔ ∀ i, i < n → x i = y i
  | 0, _, _ => ⟨fun _ _ => nofun, fun _ => rfl⟩
  | n + 1, x, y => by
    have := (x 0).val_lt; have := (y 0).val_lt
    rw [toNumber_succ, toNumber_succ]
    refine ⟨fun h i q => ?_, fun h => by rw [h 0 (by omega), (num_inj n _ _).2 fun i q => h (i + 1) (by omega)]⟩
    cases i with
    | zero => exact ZMod.val_injective 2 (by omega)
    | succ i => exact (num_inj n (fun i => x (i + 1)) fun i => y (i + 1)).1 (by omega) i (by omega)
/-- The positions of `f` that are still zero, in order. -/
def free (f : Fin a ⊕ Fin b → Bit) : List (Fin a ⊕ Fin b) := ((List.finRange a).map inl ++ (List.finRange b).map inr).filter (f · = 0)
theorem free_spec (f : Fin a ⊕ Fin b → Bit) : (free f).Nodup ∧ (∀ x, x ∈ free f ↔ f x = 0) ∧ (free f).length = a + b - cn fun x => f x = 1 := by
  have n : ((List.finRange a).map inl ++ (List.finRange b).map inr : List (Fin a ⊕ Fin b)).Nodup := List.nodup_append.2
    ⟨List.pairwise_map.2 ((List.nodup_finRange a).imp fun h e => h (inl.inj e)), List.pairwise_map.2 ((List.nodup_finRange b).imp fun h e => h (inr.inj e)), by simp⟩
  have m (x) : x ∈ free f ↔ f x = 0 := by cases x <;> simp [free]
  have n : (free f).Nodup := n.filter _
  have zeros : (free f).toFinset = Finset.univ.filter fun x => ¬ f x = 1 := by
    ext x
    rcases F01 (f x) with h | h <;> simp [m, h]
  refine ⟨n, m, ?_⟩
  rw [← List.toFinset_card_of_nodup n, zeros, card_filter_eq_card_subtype]
  exact (cn_not _).trans (by rw [Nat.card_sum, Nat.card_fin, Nat.card_fin])
/-- The rank of `x` in the list. -/
def idx (l : List α) (x : α) : ℕ := l.idxOf x
theorem idx_get {l : List α} (n : l.Nodup) {i : ℕ} (h : i < l.length) : idx l l[i] = i := n.idxOf_getElem _ h
/-- One step of the sampler: set the position that has rank `i` among those that are still zero. -/
def add (f : Fin a ⊕ Fin b → Bit) (i : ℕ) : Fin a ⊕ Fin b → Bit := fun x => if (free f)[i]? = some x then 1 else f x
/-- If a zero position is left, a step sets exactly one. -/
theorem add_eq (f : Fin a ⊕ Fin b → Bit) {j : ℕ} (h : (cn fun x => f x = 1) = j) (q : j < a + b) (d : ℕ) : ∃ x, f x = 0 ∧ d % (a + b - j) = idx (free f) x ∧ add f (d % (a + b - j)) = Function.update f x 1 := by
  obtain ⟨n, m, e⟩ := free_spec f
  have lt : d % (a + b - j) < (free f).length := by rw [e, h]; exact Nat.mod_lt _ (by omega)
  refine ⟨_, (m _).1 (List.getElem_mem lt), (idx_get n lt).symm, funext fun y => ?_⟩
  simp only [add, Function.update_apply, List.getElem?_eq_getElem lt, Option.some.injEq, eq_comm]
/-- After `j` steps the vector has `j` ones. -/
theorem pick_wt (d : ℕ → ℕ) : ∀ j, j ≤ a + b → (cn fun x : Fin a ⊕ Fin b => vectorOfRanks d j x = 1) = j
  | 0, _ => Rat.natCast_inj.1 (by rw [cn_eq]; exact Fintype.sum_eq_zero _ fun _ => ind_neg (show (0 : Bit) ≠ 1 by decide))
  | j + 1, q => by
    have h := pick_wt d j (by omega)
    obtain ⟨x, z, -, e⟩ := add_eq _ h q (d j)
    have := sum_set (fun _ z => ind (z = (1 : Bit))) (vectorOfRanks d j) x 1
    rwa [z, ind_neg (by decide), ind_pos rfl, ← cn_eq, ← cn_eq, Rat.add_zero, ← Nat.cast_add_one, Rat.natCast_inj, h, ← e] at this
/-- It depends only on the first `j` ranks. -/
theorem pick_congr {d d' : ℕ → ℕ} : ∀ j, (∀ i, i < j → d i = d' i) → (vectorOfRanks d j : Fin a ⊕ Fin b → Bit) = vectorOfRanks d' j
  | 0, _ => rfl
  | j + 1, h => by rw [vectorOfRanks, vectorOfRanks, h j (by omega), pick_congr j fun i q => h i (by omega)]
end ShannonKEM.Scheme
