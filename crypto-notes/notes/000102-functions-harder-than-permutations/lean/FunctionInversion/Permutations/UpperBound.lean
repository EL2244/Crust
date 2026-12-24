import FunctionInversion.Statements
import FunctionInversion.Background.Inverters
import Shared.Cryptography.Ideal.Basic

/-!
# Inverting a permutation by walking along its cycles

The advice lists the two ends of `2 N / T` arcs of length `T`. Given `π x`, the search applies `π` until the end of an
arc appears, jumps back to the start of that arc, and walks on to `x`. Here the arcs may overlap, so that all of them
have the same length. A short cycle needs no arc.
-/

noncomputable section
namespace FunctionInversion
open Finset Function Cryptography

namespace Permutations
variable {N T : ℕ} {π : Fin N → Fin N}

/-! ## The search -/

/-- Walk from `z` for at most `n` steps, and stop at a preimage of `y`. -/
def walkOn (y : Fin N) : ℕ → Fin N → QueryAlg (Fin N) (Fin N) (Fin N)
  | 0, z => .ret z
  | n + 1, z => .ask z fun next => if next = y then .ret z else walkOn y n next

/-- The same walk, but the first time that it reaches the end of an arc, it jumps back to the start. An arc is given as
the pair of its start and its end. -/
def walkAndJump {k : ℕ} (arcs : Fin k → Fin N × Fin N) (y : Fin N) : ℕ → Fin N → QueryAlg (Fin N) (Fin N) (Fin N)
  | 0, z => .ret z
  | n + 1, z =>
    if h : ∃ a, (arcs a).2 = z then walkOn y (n + 1) (arcs h.choose).1
    else .ask z fun next => if next = y then .ret z else walkAndJump arcs y n next

theorem walkOn_atMost (y : Fin N) (n : ℕ) (z : Fin N) : (walkOn y n z).AtMost n := by
  induction n generalizing z with
  | zero => trivial
  | succ n ih => exact fun next => by by_cases h : next = y <;> simp [h, ih]

theorem walkAndJump_atMost {k : ℕ} (arcs : Fin k → Fin N × Fin N) (y : Fin N) (n : ℕ) (z : Fin N) :
    (walkAndJump arcs y n z).AtMost n := by
  induction n generalizing z with
  | zero => trivial
  | succ n ih =>
    rw [walkAndJump]
    split_ifs
    · exact walkOn_atMost _ _ _
    · exact fun next => by by_cases h : next = y <;> simp [h, ih]

/-- A walk finds `x` if it starts fewer than `n` steps before `x`. -/
theorem run_walkOn (injective : Injective π) {x z : Fin N} {j n : ℕ} (near : j < n) (reach : π^[j] z = x) :
    (walkOn (π x) n z).run π = x := by
  induction n generalizing j z with
  | zero => omega
  | succ n ih =>
    rw [walkOn, QueryAlg.run_ask]
    split_ifs with found
    · exact injective found
    · cases j with
      | zero => exact absurd (congrArg π reach) found
      | succ j => exact ih (Nat.lt_of_succ_lt_succ near) reach

/-- The search has walked from `π x` to `z`, and `n` of its `T` steps are left. It finds `x` if these are enough to
reach either `x` itself or the end of an arc. -/
theorem run_walkAndJump (injective : Injective π) {k : ℕ} {arcs : Fin k → Fin N × Fin N}
    (length : ∀ a, π^[T] (arcs a).1 = (arcs a).2) {x z : Fin N} {j n : ℕ} (left : π^[n] z = π^[T] (π x))
    (near : j < n) (reach : π^[j] z = x ∨ ∃ a, (arcs a).2 = π^[j] z) :
    (walkAndJump arcs (π x) n z).run π = x := by
  induction n generalizing j z with
  | zero => omega
  | succ n ih =>
    rw [walkAndJump]
    split_ifs with atEnd
    · -- The jump goes back `T` steps, so it lands `n` steps before `x`.
      refine run_walkOn injective n.lt_succ_self (injective (injective.iterate T ?_))
      rw [← iterate_succ_apply' π n, ← iterate_add_apply, add_comm, iterate_add_apply, length, atEnd.choose_spec]
      exact left
    rw [QueryAlg.run_ask]
    split_ifs with found
    · exact injective found
    · cases j with
      | zero => exact absurd (congrArg π (reach.resolve_right atEnd)) found
      | succ j => exact ih left (Nat.lt_of_succ_lt_succ near) reach

/-! ## The arcs -/

/-- It takes at least `h` steps to get from a point of `E` to the next. -/
def Spaced (π : Fin N → Fin N) (h : ℕ) (E : Finset (Fin N)) : Prop := ∀ e ∈ E, ∀ j, 0 < j → j < h → π^[j] e ∉ E

/-- The stretches of `h` points that begin in a spaced set are disjoint. -/
theorem Spaced.card_le {h : ℕ} {E : Finset (Fin N)} (spaced : Spaced π h E) (injective : Injective π) : #E * h ≤ N := by
  have disjoint : Set.InjOn (fun p : Fin N × ℕ => π^[p.2] p.1) (E ×ˢ range h : Finset _) := by
    rintro ⟨e, i⟩ he ⟨e', j⟩ he' same
    simp only [mem_coe, mem_product, mem_range] at he he' same
    wlog le : j ≤ i generalizing e e' i j
    · exact (this e' j e i same.symm he' he (by omega)).symm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
    obtain rfl : π^[d] e = e' := injective.iterate j (by rwa [← iterate_add_apply])
    obtain rfl : d = 0 := by_contra fun pos => spaced e he.1 d (by omega) (by omega) he'.1
    rfl
  simpa using card_le_card_of_injOn (t := univ) _ (fun _ _ => by simp) disjoint

/-- A largest spaced set is fewer than `2 h` steps ahead of every point on a long cycle. -/
theorem exists_spaced_ahead (injective : Injective π) {h : ℕ} (pos : 0 < h) :
    ∃ E, Spaced π h E ∧ ∀ x, ∃ j, 0 < j ∧ j < 2 * h ∧ (π^[j] x = x ∨ π^[j] x ∈ E) := by
  obtain ⟨E, spaced, largest⟩ :=
    Set.exists_max_image {E | Spaced π h E} card (Set.toFinite _) ⟨∅, by simp [Spaced]⟩
  refine ⟨E, spaced, fun x => ?_⟩
  by_cases mem : π^[h] x ∈ E
  · exact ⟨h, pos, by omega, .inr mem⟩
  -- The point `h` steps ahead of `x` cannot be added, so it is close to itself or to a point of `E`.
  have crowded : ¬Spaced π h (insert (π^[h] x) E) := fun larger => by simpa [mem] using largest _ larger
  simp only [Spaced, not_forall, not_not, mem_insert] at crowded
  obtain ⟨e, rfl | he, j, j_pos, lt, close | close⟩ := crowded
  · refine ⟨j, j_pos, by omega, .inl (injective.iterate h ?_)⟩
    rwa [← iterate_add_apply, add_comm, iterate_add_apply]
  · exact ⟨j + h, by omega, by omega, .inr (by rwa [iterate_add_apply])⟩
  · obtain rfl : e = π^[h - j] x := injective.iterate j (by rwa [← iterate_add_apply, Nat.add_sub_cancel' lt.le])
    exact ⟨h - j, by omega, by omega, .inr he⟩
  · exact absurd close (spaced e he j j_pos lt)

/-- **With the right `2 N / T` arcs, the search finds every preimage.** -/
theorem exists_arcs [NeZero N] (pos : 1 ≤ T) (injective : Injective π) :
    ∃ arcs : Fin (2 * N / T) → Fin N × Fin N, ∀ x, (walkAndJump arcs (π x) T (π x)).run π = x := by
  -- The ends of the arcs are spaced `T / 2` apart.
  obtain ⟨E, spaced, ahead⟩ := exists_spaced_ahead injective (h := (T + 1) / 2) (by omega)
  have few : #E ≤ 2 * N / T := (Nat.le_div_iff_mul_le pos).2 <|
    calc #E * T ≤ #E * (2 * ((T + 1) / 2)) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ 2 * N := by rw [mul_left_comm]; exact Nat.mul_le_mul_left 2 (spaced.card_le injective)
  obtain ⟨ends, listed⟩ : ∃ ends : Fin (2 * N / T) → Fin N, ∀ e ∈ E, ∃ a, ends a = e := by
    refine ⟨fun a => E.toList.getD a 0, fun e he => ?_⟩
    obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem (mem_toList.2 he)
    exact ⟨⟨i, (lt.trans_eq E.length_toList).trans_le few⟩, by simp [List.getElem?_eq_getElem lt]⟩
  choose start length using (Finite.surjective_of_injective injective).iterate T
  refine ⟨fun a => (start (ends a), ends a), fun x => ?_⟩
  obtain ⟨_ | j, _, _, reach⟩ := ahead x
  · omega
  · exact run_walkAndJump injective (fun _ => length _) rfl (by omega : j < T) (reach.imp_right (listed _))

/-- The length of the advice: two points for each arc. -/
def adviceLength (N T : ℕ) : ℕ := 2 * Nat.clog 2 N * (2 * N / T)

theorem adviceLength_mul_le (N T : ℕ) : adviceLength N T * T ≤ 4 * N * Nat.clog 2 N :=
  calc adviceLength N T * T = 2 * Nat.clog 2 N * (2 * N / T * T) := mul_assoc _ _ _
    _ ≤ 2 * Nat.clog 2 N * (2 * N) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ = 4 * N * Nat.clog 2 N := by ring

theorem exists_inverter (N : ℕ) [NeZero N] (pos : 1 ≤ T) :
    ∃ A : Inverter N N (adviceLength N T) T, A.InvertsEveryPermutation := by
  choose! arcs correct using fun π : Fin N → Fin N => exists_arcs (π := π) pos
  have few : Fintype.card (Fin (2 * N / T) → Fin N × Fin N) ≤ 2 ^ adviceLength N T := by
    have point := Nat.le_pow_clog one_lt_two N
    rw [adviceLength, pow_mul, two_mul (Nat.clog 2 N), pow_add]
    simpa using Nat.pow_le_pow_left (Nat.mul_le_mul point point) _
  obtain ⟨A, output⟩ := Inverter.exists_of_notes few arcs (fun arcs y => walkAndJump arcs y T y)
    fun _ _ => walkAndJump_atMost _ _ _ _
  exact ⟨A, fun π x => (output _ _).trans (correct π π.injective x)⟩

end Permutations

/-- **Every permutation can be inverted with `S T = O(N log N)`.** -/
theorem permutation_upper_bound : PermutationUpperBound := fun N T _ pos =>
  have ⟨A, inverts⟩ := Permutations.exists_inverter N pos
  ⟨_, A, inverts, Permutations.adviceLength_mul_le N T⟩

end FunctionInversion
