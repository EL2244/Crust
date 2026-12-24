import Mathlib

/-!
# Moving entries through a regular network

An array of length `2 ^ d` passes through layers in which each entry either stays or is replaced by its neighbour
across one bit of the index. Such a network never invents an entry. With `O(d²)` layers it can produce any array whose
entries all occur in the input, in any order and with any repetitions.

The paper routes a permutation through a Beneš network, with control bits that describe the wiring. Here the switches
are left to the prover, and the entries will carry their addresses with them.
-/

namespace RigidMatrices

open Finset

variable {P Q α : Type} {d n : ℕ}

/-- At each position, `Y` has the entry of `U` or that of `V`. -/
def Mixes (U V Y : P → α) : Prop := ∀ x, Y x = U x ∨ Y x = V x

/-- `Y` comes from `X` by one layer for each of the lowest `n` bits. The neighbour of `x` across bit `t` is
`flip t x`. -/
def Butterfly (flip : ℕ → P → P) (n : ℕ) (X Y : P → α) : Prop :=
  ∃ Z : ℕ → P → α, Z 0 = X ∧ Z n = Y ∧ ∀ t < n, Mixes (Z t) (fun x => Z t (flip t x)) (Z (t + 1))

/-- The whole network. At level `n`, one butterfly serves the even blocks of length `2 ^ n`, and another the odd
ones. -/
def Connector (flip : ℕ → P → P) (d : ℕ) (X Y : P → α) : Prop :=
  ∃ Z : ℕ → P → α, Z d = X ∧ Z 0 = Y ∧
    ∀ n < d, ∃ U V, Butterfly flip (n + 1) (Z (n + 1)) U ∧ Butterfly flip (n + 1) (Z (n + 1)) V ∧ Mixes U V (Z n)

/-! ## No entry is invented -/

section

variable {flip : ℕ → P → P} {X Y : P → α}

theorem Butterfly.occurs (h : Butterfly flip n X Y) (x : P) : ∃ z, X z = Y x := by
  obtain ⟨Z, rfl, rfl, layers⟩ := h
  induction n generalizing x with
  | zero => exact ⟨x, rfl⟩
  | succ n ih => rcases layers n n.lt_succ_self x with e | e <;> rw [e] <;> exact ih _ fun t _ => layers t (by omega)

theorem Connector.occurs (h : Connector flip d X Y) (x : P) : ∃ z, X z = Y x := by
  obtain ⟨Z, rfl, rfl, levels⟩ := h
  induction d with
  | zero => exact ⟨x, rfl⟩
  | succ d ih =>
    obtain ⟨z, hz⟩ := ih fun n _ => levels n (by omega)
    obtain ⟨U, V, hU, hV, mixes⟩ := levels d d.lt_succ_self
    rcases mixes z with e | e <;> rw [← hz, e]
    exacts [hU.occurs z, hV.occurs z]

/-- A network restricts to any set of positions that is closed under the flips. -/
theorem Connector.comp {flip' : ℕ → Q → Q} (h : Connector flip d X Y) (f : Q → P)
    (commutes : ∀ t < d, ∀ x, f (flip' t x) = flip t (f x)) : Connector flip' d (X ∘ f) (Y ∘ f) := by
  have butterfly {n} {X Y : P → α} (le : n ≤ d) : Butterfly flip n X Y → Butterfly flip' n (X ∘ f) (Y ∘ f) := by
    rintro ⟨Z, rfl, rfl, layers⟩
    exact ⟨fun t => Z t ∘ f, rfl, rfl, fun t ht x => by simpa [commutes t (by omega)] using layers t ht (f x)⟩
  obtain ⟨Z, rfl, rfl, levels⟩ := h
  refine ⟨fun n => Z n ∘ f, rfl, rfl, fun n hn => ?_⟩
  obtain ⟨U, V, hU, hV, mixes⟩ := levels n hn
  exact ⟨_, _, butterfly hn hU, butterfly hn hV, fun x => mixes (f x)⟩

end

/-! ## Routing -/

/-- If two indices agree above bit `n` and differ in it, then they agree from bit `n` on after one flip. -/
theorem xor_two_pow_div {x s : ℕ} (same : x / 2 ^ (n + 1) = s / 2 ^ (n + 1)) (differ : x / 2 ^ n ≠ s / 2 ^ n) :
    (x ^^^ 2 ^ n) / 2 ^ n = s / 2 ^ n := by
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at same
  rw [Nat.xor_div_two_pow, Nat.div_self (Nat.two_pow_pos n)]
  have high : (x / 2 ^ n ^^^ 1) / 2 = x / 2 ^ n / 2 := by rw [Nat.xor_div_two]; simp
  have low := @Nat.xor_mod_two_eq_one (x / 2 ^ n) 1
  omega

/-- Entries travel to their destinations by correcting one bit after another, provided that no two meet on the way. -/
theorem exists_butterfly (X : ℕ → α) (S : Set ℕ) (destination : ℕ → ℕ)
    (apart : ∀ t ≤ n, ∀ s ∈ S, ∀ s' ∈ S, s / 2 ^ t = s' / 2 ^ t →
      destination s % 2 ^ t = destination s' % 2 ^ t → s = s') :
    ∃ Y, Butterfly (fun t x => x ^^^ 2 ^ t) n X Y ∧
      ∀ s ∈ S, ∀ x, x / 2 ^ n = s / 2 ^ n → x % 2 ^ n = destination s % 2 ^ n → Y x = X s := by
  classical
  induction n with
  | zero => exact ⟨X, ⟨fun _ => X, rfl, rfl, by simp⟩, by simp +contextual⟩
  | succ n ih =>
    obtain ⟨_, ⟨Z, rfl, rfl, layers⟩, arrived⟩ := ih fun t _ => apart t (by omega)
    let crosses (x : ℕ) := ∃ s ∈ S, x / 2 ^ (n + 1) = s / 2 ^ (n + 1) ∧
      x % 2 ^ (n + 1) = destination s % 2 ^ (n + 1) ∧ x / 2 ^ n ≠ s / 2 ^ n
    let Y (x : ℕ) := if crosses x then Z n (x ^^^ 2 ^ n) else Z n x
    refine ⟨Y, ⟨fun t => if t ≤ n then Z t else Y, by simp, by simp, fun t ht x => ?_⟩, fun s hs x high low => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 ht with lt | rfl
      · simpa [Nat.succ_le_of_lt lt, lt.le] using layers t lt x
      · by_cases h : crosses x <;> simp [Y, h]
    have low' : x % 2 ^ n = destination s % 2 ^ n := Nat.ModEq.of_dvd (Nat.pow_dvd_pow 2 n.le_succ) low
    by_cases stays : x / 2 ^ n = s / 2 ^ n
    · refine (ite_eq_right ?_).trans (arrived s hs x stays low')
      rintro ⟨s', hs', high', low', moves⟩
      exact moves (apart _ le_rfl s hs s' hs' (high.symm.trans high') (low.symm.trans low') ▸ stays)
    · refine (ite_eq_left ⟨s, hs, high, low, stays⟩).trans (arrived s hs _ (xor_two_pow_div high stays) ?_)
      rwa [Nat.xor_mod_two_pow, Nat.mod_self, Nat.xor_zero]

/-- Two members of a set are at least as far apart as their ranks. -/
theorem rank_gap {A : Finset ℕ} {s s' : ℕ} (hs : s ∈ A) (lt : s < s') :
    #{a ∈ A | a < s} < #{a ∈ A | a < s'} ∧ #{a ∈ A | a < s'} ≤ #{a ∈ A | a < s} + (s' - s) := by
  constructor
  · refine card_lt_card ⟨fun a ha => ?_, fun h => ?_⟩
    · exact mem_filter.2 ⟨(mem_filter.1 ha).1, (mem_filter.1 ha).2.trans lt⟩
    · exact lt_irrefl s (mem_filter.1 (h (mem_filter.2 ⟨hs, lt⟩))).2
  · rw [← Nat.card_Ico s s']
    refine (card_le_card fun a ha => ?_).trans (card_union_le _ _)
    simp only [mem_filter, mem_union, mem_Ico] at ha ⊢
    grind

/-- **Packing.** If at most half of the entries of each block of length `2 ^ (n + 1)` are marked, one butterfly moves
them into either half of the block. They keep their order, and so they never meet. -/
theorem exists_packing (X : ℕ → α) (marked : ℕ → Finset ℕ) (few : ∀ p, #(marked p) ≤ 2 ^ n) {half : ℕ} (h : half < 2) :
    ∃ Y, Butterfly (fun t x => x ^^^ 2 ^ t) (n + 1) X Y ∧
      ∀ s, s ∈ marked (s / 2 ^ (n + 1)) → ∃ x, x / 2 ^ n = 2 * (s / 2 ^ (n + 1)) + half ∧ Y x = X s := by
  let destination (s : ℕ) := 2 ^ n * (2 * (s / 2 ^ (n + 1)) + half) + #{a ∈ marked (s / 2 ^ (n + 1)) | a < s}
  have apart {t s s'} (ht : t ≤ n + 1) (hs : s ∈ marked (s / 2 ^ (n + 1))) (high : s / 2 ^ t = s' / 2 ^ t)
      (low : destination s % 2 ^ t = destination s' % 2 ^ t) : s' ≤ s := by
    by_contra! lt
    have block : s' / 2 ^ (n + 1) = s / 2 ^ (n + 1) := by
      rw [← Nat.add_sub_of_le ht, Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, high]
    have close : s' - s < 2 ^ t := by
      have := high ▸ Nat.div_add_mod s (2 ^ t)
      have := Nat.div_add_mod s' (2 ^ t)
      have := Nat.mod_lt s' (Nat.two_pow_pos t)
      omega
    have gap := rank_gap hs lt
    have zero := Nat.sub_mod_eq_zero_of_mod_eq low.symm
    simp only [destination, block] at zero
    rw [Nat.mod_eq_of_lt (by omega)] at zero
    omega
  obtain ⟨Y, butterfly, arrived⟩ := exists_butterfly (n := n + 1) X {s | s ∈ marked (s / 2 ^ (n + 1))} destination
    fun t ht s hs s' hs' high low => le_antisymm (apart ht hs' high.symm low.symm) (apart ht hs high low)
  refine ⟨Y, butterfly, fun s hs => ?_⟩
  have rank : #{a ∈ marked (s / 2 ^ (n + 1)) | a < s} < 2 ^ n :=
    (rank_gap hs s.lt_succ_self).1.trans_le ((card_filter_le _ _).trans (few _))
  have inside : destination s / 2 ^ n = 2 * (s / 2 ^ (n + 1)) + half := by
    simp only [destination]
    rw [Nat.mul_add_div (Nat.two_pow_pos n), Nat.div_eq_of_lt rank, Nat.add_zero]
  refine ⟨destination s, inside, arrived s hs _ ?_ rfl⟩
  rw [show destination s / 2 ^ (n + 1) = destination s / 2 ^ n / 2 from (Nat.div_div_eq_div_mul ..).symm]
  omega

/-- If each block of length `2 ^ d` holds the entries that it needs, then packing gives each half of the block the
entries that it needs, and so on down to single positions. -/
theorem connector_of_blocks {X Y : ℕ → α} (h : ∀ x, ∃ z, z / 2 ^ d = x / 2 ^ d ∧ X z = Y x) :
    Connector (fun t x => x ^^^ 2 ^ t) d X Y := by
  induction d generalizing X with
  | zero => exact ⟨fun _ => X, rfl, funext fun x => by simpa using h x, by simp⟩
  | succ d ih =>
    choose source block value using h
    let marked (half p : ℕ) := (range (2 ^ d)).image fun i => source (2 ^ d * (2 * p + half) + i)
    have few half p : #(marked half p) ≤ 2 ^ d := card_image_le.trans (by simp)
    choose U butterfly packed using fun half : Fin 2 => exists_packing X (marked half) (few half) half.2
    let half (x : ℕ) : Fin 2 := ⟨x / 2 ^ d % 2, by omega⟩
    obtain ⟨Z, top, rfl, levels⟩ := ih (X := fun x => U (half x) x) fun x => by
      have own : 2 * (source x / 2 ^ (d + 1)) + half x = x / 2 ^ d := by
        rw [block, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
        exact Nat.div_add_mod _ 2
      obtain ⟨z, near, e⟩ := packed (half x) (source x) <|
        mem_image.2 ⟨x % 2 ^ d, mem_range.2 (Nat.mod_lt x (Nat.two_pow_pos d)), by rw [own, Nat.div_add_mod]⟩
      rw [own] at near
      exact ⟨z, near, by rw [← value, ← e, show half z = half x by simp only [half, near]]⟩
    refine ⟨fun n => if n ≤ d then Z n else X, by simp, by simp, fun n hn => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with lt | rfl
    · simpa [Nat.succ_le_of_lt lt, lt.le] using levels n lt
    · refine ⟨U 0, U 1, by simpa using butterfly 0, by simpa using butterfly 1, fun x => ?_⟩
      rcases (by omega : half x = 0 ∨ half x = 1) with e | e <;> simp [top, e]

/-- **The network produces exactly the arrays whose entries occur in its input.** -/
theorem connector_iff {flip : ℕ → P → P} (number : P ≃ Fin (2 ^ d))
    (flips : ∀ t < d, ∀ x, (number (flip t x) : ℕ) = (number x : ℕ) ^^^ 2 ^ t) {X Y : P → α} :
    Connector flip d X Y ↔ ∀ x, ∃ z, X z = Y x := by
  refine ⟨Connector.occurs, fun h => ?_⟩
  let extend (U : P → α) (x : ℕ) := if h : x < 2 ^ d then U (number.symm ⟨x, h⟩) else X (number.symm 0)
  have restrict U : (extend U ∘ fun x => number x) = U := by ext x; simp [extend]
  have : Connector (fun t x => x ^^^ 2 ^ t) d (extend X) (extend Y) := connector_of_blocks fun x => by
    by_cases lt : x < 2 ^ d
    · obtain ⟨z, hz⟩ := h (number.symm ⟨x, lt⟩)
      exact ⟨number z, by rw [Nat.div_eq_of_lt lt, Nat.div_eq_of_lt (number z).2], by simp [extend, lt, hz]⟩
    · exact ⟨x, rfl, by simp [extend, lt]⟩
  simpa only [restrict] using this.comp (fun x => number x) flips

end RigidMatrices
