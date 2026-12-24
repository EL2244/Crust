import LossyFunctions.Permutable.Paths

/-!
# A permutation from merges

Lay out `2 ^ m` cards. A first merge deals them, in order, into two equal piles. A second deals each pile into two, and
so on, until after `m` rounds each card is alone. Two neighboring cards stay neighbors up to the round that parts them.
Exchanging their two steps in that round swaps the two cards and moves no other.
-/

noncomputable section
namespace LossyFunctions.Permutable
open Function

/-! ## One round -/

/-- In each block of `2 * n` places, the cards at flat steps go to the first half and those at rising steps to the
second. -/
def deal (n : ℕ) (R : ℕ → ℕ) (z : ℕ) : ℕ := z / (2 * n) * n + if R (z + 1) = R z then z - R z else n + R z

/-- Binary search: the first `i` digits of the largest number of `b` digits that satisfies `P`. -/
def search (P : ℕ → Prop) [DecidablePred P] (b : ℕ) : (i : ℕ) → ℕ
  | 0 => 0
  | i + 1 => if P ((2 * search P b i + 1) * 2 ^ (b - (i + 1))) then 2 * search P b i + 1 else 2 * search P b i

/-- The place from which the card at `x` was dealt: the last one before which its pile had not grown beyond `x`. -/
def gather (b n : ℕ) (R : ℕ → ℕ) (x : ℕ) : ℕ :=
  search (fun z => x / (2 * n) * n + (if x % (2 * n) < n then z - R z else n + R z) ≤ x) b b

/-- The steps `y` and `y + 1` differ, so the two cards go to different piles. -/
def Parts (R : ℕ → ℕ) (y : ℕ) : Prop := R y + R (y + 2) ≠ 2 * R (y + 1)

instance {R : ℕ → ℕ} {y : ℕ} : Decidable (Parts R y) := inferInstanceAs (Decidable (_ ≠ _))

theorem search_eq {P : ℕ → Prop} [DecidablePred P] {b z i : ℕ} (h : ∀ x, P x ↔ x ≤ z) (lt : z < 2 ^ b) (le : i ≤ b) :
    search P b i = z / 2 ^ (b - i) := by
  induction i with
  | zero => exact (Nat.div_eq_of_lt lt).symm
  | succ i ih =>
    simp only [search, ih (by omega), h, ← Nat.le_div_iff_mul_le (Nat.two_pow_pos _)]
    rw [show b - i = b - (i + 1) + 1 by omega, pow_succ, ← Nat.div_div_eq_div_mul]
    split_ifs <;> omega

theorem reflect_of_not_parts {R : ℕ → ℕ} {y : ℕ} (h : ¬ Parts R y) : reflect y R = R := by
  funext z
  unfold Parts at h
  unfold reflect
  grind

namespace IsMerge
variable {n y z b : ℕ} {R : ℕ → ℕ}

/-- Where a place lies in its block, which begins at `2 * s` and at the height `s`. -/
theorem block (h : IsMerge n R) (pos : 0 < n) (z : ℕ) : ∃ s, z / (2 * n) * n = s ∧ 2 * s ≤ z ∧ z < 2 * s + 2 * n ∧
    s ≤ R z ∧ R z + s ≤ z ∧ R z ≤ R (z + 1) ∧ R (z + 1) ≤ R z + 1 ∧ R (z + 1) ≤ s + n ∧ z + 1 ≤ R (z + 1) + s + n := by
  have low := Nat.div_mul_le_self z (2 * n)
  have high : z + 1 ≤ (z / (2 * n) + 1) * (2 * n) := (Nat.div_lt_iff_lt_mul (by omega)).1 (Nat.lt_succ_self _)
  have before := h.climbs low
  have after := h.climbs high
  have ⟨_, _⟩ := h.step z
  rw [h.balanced] at before after
  simp only [add_one_mul, mul_left_comm _ 2] at low high before after
  exact ⟨_, rfl, by omega⟩

theorem deal_div (h : IsMerge n R) (pos : 0 < n) (z : ℕ) : deal n R z / (2 * n) = z / (2 * n) := by
  obtain ⟨s, hs, _⟩ := h.block pos z
  refine Nat.div_eq_of_lt_le ?_ ?_ <;> simp only [deal, add_one_mul, mul_left_comm _ 2, hs] <;> split_ifs <;> omega

theorem gather_deal (h : IsMerge n R) (pos : 0 < n) (lt : z < 2 ^ b) : gather b n R (deal n R z) = z := by
  refine (search_eq (fun x => ?_) lt le_rfl).trans (by simp)
  obtain ⟨s, hs, _⟩ := h.block pos z
  have split := Nat.div_add_mod' (deal n R z) (2 * n)
  rw [h.deal_div pos, mul_left_comm] at split
  rw [h.deal_div pos]
  generalize deal n R z % (2 * n) = r at *
  simp only [deal, hs] at split ⊢
  obtain order | order : z + 1 ≤ x ∨ x ≤ z := by omega
  all_goals
    have := h.climbs order
    split_ifs at split ⊢ <;> omega

theorem deal_injective (h : IsMerge n R) (pos : 0 < n) : Injective (deal n R) := fun z z' e => by
  have := Nat.lt_two_pow_self (n := z + z')
  rw [← h.gather_deal (b := z + z') (z := z) pos (by omega), e, h.gather_deal pos (by omega)]

/-- Neighbors that go to the same pile are neighbors in it. -/
theorem deal_succ (h : IsMerge n R) (pos : 0 < n) (inside : ¬ 2 * n ∣ y + 1) (together : ¬ Parts R y) :
    deal n R (y + 1) = deal n R y + 1 ∧ ¬ n ∣ deal n R y + 1 := by
  obtain ⟨s, hs, _⟩ := h.block pos y
  obtain ⟨s', hs', _⟩ := h.block pos (y + 1)
  have same : (y + 1) / (2 * n) = y / (2 * n) := Nat.succ_div_of_not_dvd inside
  have straight : R y + R (y + 1 + 1) = 2 * R (y + 1) := not_not.1 together
  rw [same] at hs'
  refine ⟨by simp only [deal, same]; split_ifs <;> omega, ?_⟩
  have start : n * (2 * (y / (2 * n))) = 2 * s := by rw [← hs]; ring
  rw [deal]
  split_ifs
  · apply Nat.not_dvd_of_lt_of_lt_mul_succ (k := 2 * (y / (2 * n))) <;> simp only [mul_add_one, start] <;> omega
  · apply Nat.not_dvd_of_lt_of_lt_mul_succ (k := 2 * (y / (2 * n)) + 1) <;> simp only [mul_add_one, start] <;> omega

/-- Neighbors that go to different piles are swapped by exchanging their steps. -/
theorem deal_reflect (h : IsMerge n R) (inside : ¬ 2 * n ∣ y + 1) (parts : Parts R y) (z : ℕ) :
    deal n (Permutable.reflect y R) z = deal n R (Equiv.swap y (y + 1) z) := by
  have same : (y + 1) / (2 * n) = y / (2 * n) := Nat.succ_div_of_not_dvd inside
  have ⟨_, _⟩ := h.step y
  have ⟨_, _⟩ : Climbs 1 (R (y + 1)) (R (y + 2)) := h.step (y + 1)
  have : R (y + 1 + 1) = R (y + 2) := rfl
  have := h.le_self y
  unfold Parts at parts
  by_cases first : z = y
  · simp [first, deal, Permutable.reflect, same]
    split_ifs <;> omega
  by_cases second : z = y + 1
  · simp [second, deal, Permutable.reflect, same]
    split_ifs <;> omega
  · simp [Equiv.swap_apply_of_ne_of_ne first second, deal, Permutable.reflect, first, second]

end IsMerge

/-! ## All the rounds -/

/-- A merge for each of the `m` rounds. -/
def AreMerges (m : ℕ) (R : ℕ → ℕ → ℕ) : Prop := ∀ j, IsMerge (2 ^ (m - 1 - j)) (R j)

/-- Where the card `z` lies after `j` rounds. -/
def place (m : ℕ) (R : ℕ → ℕ → ℕ) (z : ℕ) : (j : ℕ) → ℕ
  | 0 => z
  | j + 1 => deal (2 ^ (m - 1 - j)) (R j) (place m R z j)

/-- Where the card that ends at `x` lies `i` rounds before the end. -/
def source (m : ℕ) (R : ℕ → ℕ → ℕ) (x : ℕ) : (i : ℕ) → ℕ
  | 0 => x
  | i + 1 => gather m (2 ^ i) (R (m - 1 - i)) (source m R x i)

/-- The round that parts the cards `y` and `y + 1`. -/
def parting (m : ℕ) (R : ℕ → ℕ → ℕ) (y : ℕ) : ℕ :=
  Nat.find (p := fun j => m ≤ j ∨ Parts (R j) (place m R y j)) ⟨m, .inl le_rfl⟩

variable {m y z j : ℕ} {R R' : ℕ → ℕ → ℕ}

theorem place_congr (h : ∀ i < j, R i = R' i) (z : ℕ) : place m R z j = place m R' z j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [place, place, h j j.lt_succ_self, ih fun i lt => h i (by omega)]

theorem parting_le : parting m R y ≤ m := Nat.find_min' _ (.inl le_rfl)

theorem le_parting_iff : j ≤ parting m R y ↔ ∀ i < j, i < m ∧ ¬ Parts (R i) (place m R y i) := by
  simp only [parting, Nat.le_find_iff, not_or, not_le]

/-- Whether the two cards reach a round together depends on the rounds before it. -/
theorem le_parting_congr (h : ∀ i < j, R i = R' i) : j ≤ parting m R y ↔ j ≤ parting m R' y := by
  simp only [le_parting_iff]
  exact forall₂_congr fun i lt => by rw [h i lt, place_congr fun i' _ => h i' (by omega)]

namespace AreMerges

theorem place_lt (h : AreMerges m R) (lt : z < 2 ^ m) (le : j ≤ m) : place m R z j < 2 ^ m := by
  induction j with
  | zero => exact lt
  | succ j ih =>
    have blocks : 2 ^ m = 2 ^ j * (2 * 2 ^ (m - 1 - j)) := by rw [← pow_succ', ← pow_add]; congr 1; omega
    have := ih (by omega)
    rw [blocks, ← Nat.div_lt_iff_lt_mul (by positivity)] at this ⊢
    rwa [place, (h j).deal_div (Nat.two_pow_pos _)]

theorem source_place (h : AreMerges m R) (lt : z < 2 ^ m) : source m R (place m R z m) m = z := by
  suffices ∀ i ≤ m, source m R (place m R z m) i = place m R z (m - i) by simpa [place] using this m le_rfl
  intro i le
  induction i with
  | zero => rfl
  | succ i ih =>
    have := (h (m - 1 - i)).gather_deal (Nat.two_pow_pos _) (h.place_lt (j := m - 1 - i) lt (by omega))
    rw [source, ih (by omega), show m - i = m - 1 - i + 1 by omega, place, show m - (i + 1) = m - 1 - i by omega]
    rwa [show m - 1 - (m - 1 - i) = i by omega] at this ⊢

theorem place_injective (h : AreMerges m R) (j : ℕ) : Injective (place m R · j) := by
  induction j with
  | zero => exact injective_id
  | succ j ih => exact ((h j).deal_injective (Nat.two_pow_pos _)).comp ih

/-- Until they are parted, the two cards are neighbors in one pile, which still has to be dealt. -/
theorem together (h : AreMerges m R) (lt : y + 1 < 2 ^ m) (le : j ≤ parting m R y) :
    place m R (y + 1) j = place m R y j + 1 ∧ j < m ∧ ¬ 2 * 2 ^ (m - 1 - j) ∣ place m R y j + 1 := by
  have restate {j z : ℕ} (inside : ¬ 2 ^ (m - j) ∣ z) : j < m ∧ ¬ 2 * 2 ^ (m - 1 - j) ∣ z := by
    have : m - j ≠ 0 := fun e => inside (by simp [e])
    exact ⟨by omega, by rwa [← pow_succ', show m - 1 - j + 1 = m - j by omega]⟩
  induction j with
  | zero => exact ⟨rfl, restate (Nat.not_dvd_of_pos_of_lt y.succ_pos lt)⟩
  | succ j ih =>
    obtain ⟨next, -, inside⟩ := ih (by omega)
    obtain ⟨still, inside⟩ := (h j).deal_succ (Nat.two_pow_pos _) inside (le_parting_iff.1 le j j.lt_succ_self).2
    exact ⟨by rw [place, next, still, place], restate (by rwa [show m - (j + 1) = m - 1 - j by omega])⟩

/-- **One exchange of steps swaps two neighboring cards.** -/
theorem place_reflect (h : AreMerges m R) (lt : y + 1 < 2 ^ m) (hj : j = parting m R y) (z : ℕ) :
    place m (update R j (reflect (place m R y j) (R j))) z m = place m R (Equiv.swap y (y + 1) z) m := by
  obtain ⟨next, early, inside⟩ := h.together lt hj.le
  have parts : Parts (R j) (place m R y j) := by
    subst hj
    exact (Nat.find_spec (p := fun j => m ≤ j ∨ Parts (R j) (place m R y j)) _).resolve_left (not_le.2 early)
  suffices ∀ i, j + 1 ≤ i →
      place m (update R j (reflect (place m R y j) (R j))) z i = place m R (Equiv.swap y (y + 1) z) i from
    this m early
  intro i later
  induction i, later using Nat.le_induction with
  | base =>
    rw [place, update_self, place_congr (R := update R j _) (fun i lt => update_of_ne lt.ne _ _),
      (h j).deal_reflect inside parts, ← next]
    exact congrArg _ ((h.place_injective j).swap_apply y (y + 1) z)
  | succ i later ih => rw [place, ih, update_of_ne (by omega), place]

end AreMerges

end LossyFunctions.Permutable
