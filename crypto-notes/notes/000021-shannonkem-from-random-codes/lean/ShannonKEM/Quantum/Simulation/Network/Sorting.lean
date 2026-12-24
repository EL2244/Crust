import Shared.Complexity.Circuit.Sorting
import ShannonKEM.Definitions.Programs
/-!
# Sorting and merging networks

Batcher's networks, in a form that records how each comparator is set. With these settings other data can
follow the keys through the network, or go back the way that they came.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation
open Classical Sum Function Complexity.Batcher
variable {C Pos : Type} {k : ℕ}

/-- Every stage divides the positions into pairs, one for each comparator. -/
abbrev Network (C Pos : Type) : Type := ℕ → C × Bool ≃ Pos

namespace Network
variable (N : Network C Pos) (x : Pos → ℕ)

/-- Exchange the two sides of some of the comparators. -/
def cross (set : C → Bool) : Equiv.Perm (C × Bool) :=
  Involutive.toPerm (fun p => (p.1, set p.1 ^^ p.2)) fun p => by simp

/-- Where the key at each position has come from, after `s` stages. A comparator puts the larger of its
keys on the side `true`. -/
def order : ℕ → Equiv.Perm Pos
  | 0 => .refl _
  | s + 1 => ((N s).symm.trans <|
    (cross fun c => x (order s (N s (c, true))) < x (order s (N s (c, false)))).trans (N s)).trans
      (order s)

/-- Whether comparator `c` of stage `s` exchanges its keys. -/
def exchanges (s : ℕ) (c : C) : Bool := x (N.order x s (N s (c, true))) < x (N.order x s (N s (c, false)))

theorem order_succ (s : ℕ) (c : C) (b : Bool) :
    N.order x (s + 1) (N s (c, b)) = N.order x s (N s (c, N.exchanges x s c ^^ b)) := by
  simp only [order, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

theorem key_succ (s : ℕ) (c : C) (b : Bool) : x (N.order x (s + 1) (N s (c, b))) =
    cond b (max (x (N.order x s (N s (c, false)))) (x (N.order x s (N s (c, true)))))
      (min (x (N.order x s (N s (c, false)))) (x (N.order x s (N s (c, true))))) := by
  rw [order_succ]
  cases h : N.exchanges x s c <;> cases b <;> simp [exchanges] at h ⊢ <;> omega

/-- The pairs `i` and `i xor m` form a stage. -/
theorem exists_stage {m : ℕ} (pos : 0 < m) (small : m < 2 ^ (k + 1)) :
    ∃ e : Fin (2 ^ k) × Bool ≃ Fin (2 ^ (k + 1)), ∀ c,
      (e (c, false)).1 ^^^ m = e (c, true) ∧ (e (c, false)).1 < e (c, true) := by
  let other (i : Fin (2 ^ (k + 1))) : Fin (2 ^ (k + 1)) := ⟨i ^^^ m, Nat.xor_lt_two_pow i.2 small⟩
  have twice i : other (other i) = i := Fin.ext (Nat.xor_xor_cancel_right ..)
  have moves i : other i ≠ i := fun h => pos.ne' (by
    simpa [other, ← Nat.xor_assoc] using congrArg (fun j : Fin _ => i.1 ^^^ j.1) h)
  let Lower := {i // i < other i}
  have bijective : Bijective fun p : Lower × Bool => cond p.2 (other p.1.1) p.1.1 := by
    refine ⟨?_, fun i => (lt_or_gt_of_ne (moves i)).elim
      (fun h => ⟨(⟨other i, by rwa [twice]⟩, true), twice i⟩) fun h => ⟨(⟨i, h⟩, false), rfl⟩⟩
    have apart (i j : Lower) : i.1 ≠ other j.1 := fun h => lt_asymm j.2 (by simpa [h, twice] using i.2)
    rintro ⟨i, _ | _⟩ ⟨j, _ | _⟩ h
    exacts [congrArg (·, false) (Subtype.ext h), (apart i j h).elim, (apart j i h.symm).elim,
      congrArg (·, true) (Subtype.ext (LeftInverse.injective twice h))]
  have count := Fintype.card_congr (Equiv.ofBijective _ bijective)
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at count
  obtain ⟨name⟩ : Nonempty (Fin (2 ^ k) ≃ Lower) :=
    ⟨Fintype.equivOfCardEq (by rw [Fintype.card_fin]; omega)⟩
  exact ⟨(name.prodCongr (.refl _)).trans (.ofBijective _ bijective), fun c => ⟨rfl, (name c).2⟩⟩

/-- **The zero-one principle.** A network sorts the keys if it sorts their comparisons with every
threshold. -/
theorem exists_of_masks (rank : Fin (2 ^ (k + 1)) ≃ Pos) (ms : List ℕ)
    (valid : ∀ m ∈ ms, 0 < m ∧ m < 2 ^ (k + 1)) : ∃ N : Network (Fin (2 ^ k)) Pos, ∀ x : Pos → ℕ,
      (∀ θ, Sorted (2 ^ (k + 1)) (run ms fun i => ∀ h, θ ≤ x (rank ⟨i, h⟩))) →
        Monotone fun i => x (N.order x ms.length (rank i)) := by
  have stages (s : ℕ) : 0 < ms.getD s 1 ∧ ms.getD s 1 < 2 ^ (k + 1) := by
    rcases lt_or_ge s ms.length with h | h
    · simpa [h] using valid _ (List.getElem_mem h)
    · simp [h]
  choose e pairs using fun s => exists_stage (stages s).1 (stages s).2
  let N : Network (Fin (2 ^ k)) Pos := fun s => (e s).trans rank
  refine ⟨N, fun x sorted i j le => ?_⟩
  have follows (θ s : ℕ) (hs : s ≤ ms.length) (i : Fin (2 ^ (k + 1))) :
      run (ms.take s) (fun i => ∀ h, θ ≤ x (rank ⟨i, h⟩)) i ↔ θ ≤ x (N.order x s (rank i)) := by
    induction s generalizing i with
    | zero => exact ⟨(· i.2), fun h _ => h⟩
    | succ s ih =>
      obtain ⟨⟨c, b⟩, rfl⟩ := (e s).surjective i
      have last (marks) : run (ms.take (s + 1)) marks = step (ms.getD s 1) (run (ms.take s) marks) := by
        rw [run, List.take_succ_eq_append_getElem hs, List.foldl_append]
        simp [run, Nat.lt_of_succ_le hs]
      rw [last, show x (N.order x (s + 1) (rank (e s (c, b)))) = _ from N.key_succ x s c b]
      cases b
      · rw [(step_pair (pairs s c).1 (pairs s c).2).1, ih (by omega), ih (by omega)]
        exact le_min_iff.symm
      · rw [(step_pair (pairs s c).1 (pairs s c).2).2, ih (by omega), ih (by omega)]
        exact le_max_iff.symm
  obtain ⟨p, hp⟩ := sorted (x (N.order x ms.length (rank i)))
  replace follows θ := ms.take_length ▸ follows θ _ le_rfl
  exact (follows _ j).1 ((hp j j.2).2 (((hp i i.2).1 ((follows _ i).2 le_rfl)).trans le))

private theorem pos_of_mem_cleaners : ∀ m ∈ cleaners k, 0 < m := by
  induction k with
  | zero => nofun
  | succ k ih => exact List.forall_mem_cons.2 ⟨Nat.two_pow_pos k, ih⟩

private theorem pos_of_mem_masks : ∀ m ∈ masks k, 0 < m := by
  induction k with
  | zero => nofun
  | succ k ih =>
    have := Nat.two_pow_pos k
    exact List.forall_mem_append.2 ⟨ih, List.forall_mem_cons.2 ⟨by omega, pos_of_mem_cleaners⟩⟩

/-- `2^n` keys are sorted in `n (n + 1) / 2` stages. -/
theorem exists_sorter (k : ℕ) : ∃ N : Network (Fin (2 ^ k)) (Fin (2 ^ (k + 1))), ∀ x : _ → ℕ,
    Monotone fun i => x (N.order x ((k + 1) * (k + 1 + 1) / 2) i) := by
  obtain ⟨N, sorts⟩ := exists_of_masks (.refl _) (masks (k + 1))
    fun m h => ⟨pos_of_mem_masks m h, lt_of_mem_masks m h⟩
  rw [← two_mul_length_masks, Nat.mul_div_cancel_left _ two_pos]
  exact ⟨N, fun x => sorts x fun _ => sorted_run ..⟩

private theorem exists_threshold {n : ℕ} {x : Fin n → ℕ} (sorted : Monotone x) (θ : ℕ) :
    ∃ p ≤ n, ∀ i, θ ≤ x i ↔ p ≤ i.1 := by
  have some : ∃ p, ∀ h : p < n, θ ≤ x ⟨p, h⟩ := ⟨n, by simp⟩
  exact ⟨Nat.find some, Nat.find_min' some (by simp), fun i => ⟨fun h => Nat.find_min' some fun _ => h,
    fun h => (Nat.find_spec some (h.trans_lt i.2)).trans (sorted h)⟩⟩

/-- Two sorted lists with `2^n` keys in all are merged in `n` stages. The second enters in reverse. -/
theorem exists_merger {a b : ℕ} (total : a + b = 2 ^ (k + 1)) :
    ∃ (N : Network (Fin (2 ^ k)) (Fin a ⊕ Fin b)) (rank : Fin (2 ^ (k + 1)) ≃ Fin a ⊕ Fin b),
      ∀ x y, Monotone x → Monotone y → Monotone fun i => (x ⧺ y) (N.order (x ⧺ y) (k + 1) (rank i)) := by
  let place : Fin a ⊕ Fin b ≃ Fin (2 ^ (k + 1)) :=
    (((Equiv.refl _).sumCongr Fin.revPerm).trans finSumFinEquiv).trans (finCongr total)
  obtain ⟨N, sorts⟩ := exists_of_masks place.symm (cleaners (k + 1))
    fun m h => ⟨pos_of_mem_cleaners m h, lt_of_mem_cleaners m h⟩
  rw [length_cleaners] at sorts
  refine ⟨N, place.symm, fun x y hx hy => sorts _ fun θ => Bitonic.sorted ?_⟩
  obtain ⟨p, _, hp⟩ := exists_threshold hx θ
  obtain ⟨q, _, hq⟩ := exists_threshold hy θ
  have interval (i) : θ ≤ (x ⧺ y) i ↔ p ≤ (place i).1 ∧ (place i).1 < a + b - q := by
    rcases i with i | i
    · exact (hp i).trans (show _ ↔ p ≤ i.1 ∧ i.1 < _ by omega)
    · exact (hq i).trans (show _ ↔ p ≤ a + (b - (i.1 + 1)) ∧ a + (b - (i.1 + 1)) < _ by omega)
  exact ⟨p, a + b - q, .inl fun i hi => by simp [interval, hi]⟩

end Network
end ShannonKEM.KEM.Simulation
