import Shared.Complexity.DataMovement.Comparison

/-!
# A sorting network of depth `O(log² n)`

This is Pratt's form of Shellsort, which has the size of Batcher's network and works for every `n`. Call a list `h`-sorted if
entries at distance `h` are in order. In a list that is `2h`-sorted and `3h`-sorted, the pairs at distance `h` that are out of
order are disjoint. Swapping them all at once makes the list `h`-sorted, and keeps it `g`-sorted for every `g`. So one pass for
each distance `2ᵃ 3ᵇ` ends with a list that is 1-sorted.
-/

noncomputable section
namespace Complexity.Pratt

variable {n : ℕ} {X : Type} (key : X → ℕ)

/-- Entries at distance `h` are in order. -/
def SortedAt (h : ℕ) (x : Fin n → X) : Prop := ∀ i j : Fin n, j.val = i + h → key (x i) ≤ key (x j)

/-- The place `h` steps to the right of `i`, or `i` itself if there is none. -/
def right (h : ℕ) (i : Fin n) : Fin n := if lt : i + h < n then ⟨i + h, lt⟩ else i

/-- The place `h` steps to the left of `i`, or `i` itself if there is none. -/
def left (h : ℕ) (i : Fin n) : Fin n := if h ≤ i.val then ⟨i - h, by omega⟩ else i

theorem right_spec (h : ℕ) (i : Fin n) : (right h i).val = i + h ∨ right h i = i ∧ n ≤ i + h := by
  unfold right; grind

theorem left_spec (h : ℕ) (i : Fin n) : i.val = left h i + h ∨ left h i = i ∧ i < h := by
  unfold left; grind

/-- The neighbor at distance `h` with which `i` is out of order, if there is one. -/
def partner (h : ℕ) (x : Fin n → X) (i : Fin n) : Fin n :=
  if key (x (right h i)) < key (x i) then right h i else if key (x i) < key (x (left h i)) then left h i else i

/-- Swap all pairs at distance `h` that are out of order. -/
def pass (h : ℕ) (x : Fin n → X) : Fin n → X := fun i => x (partner key h x i)

section OnePass
variable {key} {h g : ℕ} {x : Fin n → X}

/-- The two neighbors of an entry are in order, so at most one of them is out of order with it. -/
theorem neighbors_le (two : SortedAt key (2 * h) x) (i : Fin n) :
    left h i = i ∨ right h i = i ∨ key (x (left h i)) ≤ key (x (right h i)) := by
  have := two (left h i) (right h i)
  have := right_spec h i
  have := left_spec h i
  omega

theorem partner_involutive (two : SortedAt key (2 * h) x) : Function.Involutive (partner key h x) := fun i => by
  have left_right : right h i ≠ i → left h (right h i) = i := by unfold left right; grind
  have right_left : left h i ≠ i → right h (left h i) = i := by unfold left right; grind
  have := neighbors_le two (right h i)
  unfold partner
  grind

/-- A pass replaces each entry by the median of itself and its two neighbors. This is a monotone operation. -/
theorem SortedAt.pass (sorted : SortedAt key g x) (two : SortedAt key (2 * h) x) : SortedAt key g (pass key h x) := by
  intro i j distance
  have middles := sorted i j distance
  have rights : right h i ≠ i ∧ key (x (right h i)) ≤ key (x (right h j)) ∨ right h j = j := by
    have := sorted (right h i) (right h j)
    have := right_spec h i
    have := right_spec h j
    omega
  have lefts : left h j ≠ j ∧ key (x (left h i)) ≤ key (x (left h j)) ∨ left h i = i := by
    have := sorted (left h i) (left h j)
    have := left_spec h i
    have := left_spec h j
    omega
  have := neighbors_le two i
  have := neighbors_le two j
  unfold Pratt.pass partner
  grind (splits := 20)

theorem sortedAt_pass (two : SortedAt key (2 * h) x) (three : SortedAt key (3 * h) x) : SortedAt key h (pass key h x) := by
  intro i j distance
  have : right h i = j := by unfold right; grind
  have : left h j = i := by unfold left; grind
  have : left h i = i ∨ key (x (left h i)) ≤ key (x j) := by
    have := two (left h i) j
    have := left_spec h i
    omega
  have : right h j = j ∨ key (x i) ≤ key (x (right h j)) := by
    have := two i (right h j)
    have := right_spec h j
    omega
  have : left h i = i ∨ right h j = j ∨ key (x (left h i)) ≤ key (x (right h j)) := by
    have := three (left h i) (right h j)
    have := left_spec h i
    have := right_spec h j
    omega
  unfold pass partner
  grind

end OnePass

/-- Distance number `t` of the `d²` distances `2ᵃ 3ᵇ` with `a, b < d`. -/
def distance (d t : ℕ) : ℕ := 2 ^ (t / d) * 3 ^ (t % d)

/-- The list after the passes for the last `t` distances, in descending order. -/
def passes (d : ℕ) : ℕ → (Fin n → X) → Fin n → X
  | 0, x => x
  | t + 1, x => pass key (distance d (d * d - (t + 1))) (passes d t x)

theorem passes_spec {d : ℕ} (short : n ≤ 2 ^ d) (x : Fin n → X) {t : ℕ} (le : t ≤ d * d) :
    (∃ π : Equiv.Perm (Fin n), ∀ i, passes key d t x i = x (π i)) ∧
      ∀ a b, d * d ≤ d * a + b + t → SortedAt key (2 ^ a * 3 ^ b) (passes key d t x) := by
  have far {a b : ℕ} (large : d ≤ a ∨ d ≤ b) (y : Fin n → X) : SortedAt key (2 ^ a * 3 ^ b) y := fun i j _ => by
    have : 2 ^ d ≤ 2 ^ a * 3 ^ b :=
      calc 2 ^ d ≤ 2 ^ (a + b) := Nat.pow_le_pow_right two_pos (by omega)
        _ ≤ 2 ^ a * 3 ^ b := by rw [pow_add]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) b)
    omega
  induction t with
  | zero =>
    refine ⟨⟨1, fun _ => rfl⟩, fun a b late => far ?_ _⟩
    by_contra! small
    nlinarith [small.1, small.2]
  | succ t ih =>
    obtain ⟨⟨π, permuted⟩, sorted⟩ := ih (by omega)
    obtain ⟨s, hs⟩ : ∃ s, d * d - (t + 1) = s := ⟨_, rfl⟩
    have digits := Nat.div_add_mod s d
    have two : SortedAt key (2 * distance d s) (passes key d t x) := by
      rw [distance, ← mul_assoc, ← pow_succ']
      exact sorted _ _ (by rw [mul_add_one]; rcases d with _ | d <;> omega)
    have three : SortedAt key (3 * distance d s) (passes key d t x) := by
      rw [distance, mul_left_comm, ← pow_succ']
      exact sorted _ _ (by omega)
    rw [passes, hs]
    refine ⟨⟨(Equiv.ofBijective _ (partner_involutive two).bijective).trans π, fun i => permuted _⟩, fun a b late => ?_⟩
    by_cases earlier : d * d ≤ d * a + b + t
    · exact (sorted a b earlier).pass two
    by_cases large : d ≤ b
    · exact far (.inr large) _
    obtain ⟨rfl, rfl⟩ : s / d = a ∧ s % d = b := (Nat.div_mod_unique (by omega)).2 ⟨by omega, by omega⟩
    exact sortedAt_pass two three

theorem SortedAt.monotone {key : X → ℕ} {x : Fin n → X} (sorted : SortedAt key 1 x) : Monotone fun i => key (x i) := by
  rintro ⟨i, hi⟩ ⟨j, hj⟩ (le : i ≤ j)
  induction le with
  | refl => exact le_rfl
  | @step j _ ih => exact (ih (by omega)).trans (sorted ⟨j, by omega⟩ ⟨j + 1, hj⟩ rfl)

theorem isSorter {d k : ℕ} {Y : Type} (short : n ≤ 2 ^ d) :
    IsSorter (passes (n := n) (fun y : (Fin k → F2) × Y => num y.1) d (d * d)) := fun x _ => by
  obtain ⟨⟨π, permuted⟩, sorted⟩ := passes_spec (fun y : (Fin k → F2) × Y => num y.1) short x le_rfl
  exact ⟨π, permuted, by simpa only [permuted] using (sorted 0 0 (by omega)).monotone⟩

end Pratt

open Pratt
variable {α : Type} {e : α → Tree} {n d k : α → ℕ} {Y : α → Type} [∀ a, Bits (Y a)] [∀ a, Coded (Idx (Y a))]

theorem Pratt.uCircO_pass {h : α → ℕ} (hn : PTime e n) (hk : PTime e k) (hh : PTime e h) (hY : Listed e fun a => Idx (Y a)) :
    UCircO e (fun a => pass (n := n a) (fun y : (Fin (k a) → F2) × Y a => num y.1) (h a))
      fun a => n a * (k a + len (Y a) + 1) := by
  let Item (a : α) := (Fin (k a) → F2) × Y a
  have listed : Listed e fun a => Idx ((Fin (k a) → F2) × Y a) := by ptime
  have less := (UCircO.num_lt hk).mono fun a => Nat.le_add_right (k a) (len (Y a))
  have median : UCircO e (fun a (y : Item a × Item a × Item a) =>
      if num y.2.2.1 < num y.2.1.1 then y.2.2 else if num y.2.1.1 < num y.1.1 then y.1 else y.2.1) fun a => k a + len (Y a) :=
    .ite listed (by simp [Item]) (less.inputs (fun a (y : Item a × Item a × Item a) => (y.2.2.1, y.2.1.1)) (by ptime))
      UProj.id.snd.snd.bigO <|
    .ite listed (by simp [Item]) (less.inputs (fun a (y : Item a × Item a × Item a) => (y.2.1.1, y.1.1)) (by ptime))
      UProj.id.fst.bigO UProj.id.snd.fst.bigO
  refine (UCircO.pi (.fin hn) (fun a => k a + len (Y a)) (((median.pull _ ptree_ext).inputs
    (fun (p : Σ a, Fin (n a)) (x : Fin (n p.1) → Item p.1) =>
      (x (Pratt.left (h p.1) p.2), x p.2, x (Pratt.right (h p.1) p.2)))
    (by unfold Pratt.left Pratt.right; ptime)).congr fun p x => ?_)).mono (by simp)
  simp only [pass, partner, apply_ite x]

/-- **Sorting** at most `2 ^ d` items takes `O(d²)` gates for each bit. -/
theorem exists_uniform_sorter (hn : PTime e n) (hd : PTime e d) (hk : PTime e k) (small : PBound e fun a => 2 ^ d a)
    (hY : Listed e fun a => Idx (Y a)) (short : ∀ a, n a ≤ 2 ^ d a) :
    ∃ sort : ∀ a, (Fin (n a) → (Fin (k a) → F2) × Y a) → Fin (n a) → (Fin (k a) → F2) × Y a,
      (∀ a, IsSorter (sort a)) ∧ UCircO e sort fun a => d a * d a * (n a * (k a + len (Y a) + 1) + 1) := by
  refine ⟨_, fun a => isSorter (short a), ?_⟩
  let e' := ext e fun a => Fin (d a * d a)
  have d_pos (p : Σ a, Fin (d a * d a)) : 0 < d p.1 := Nat.pos_of_mul_pos_right p.2.pos
  have twos : PBound e' fun p => 2 ^ (((d p.1 * d p.1 - (p.2 + 1))) / d p.1) :=
    (small.pull _ ptree_ext).two_pow_of_le fun p => Nat.div_le_of_le_mul (Nat.sub_le _ _)
  have threes : PBound e' fun p => 3 ^ (((d p.1 * d p.1 - (p.2 + 1))) % d p.1) :=
    ((small.mul small).pull _ ptree_ext).of_le fun p => by
      rw [← mul_pow]
      exact (Nat.pow_le_pow_left (by norm_num) _).trans (Nat.pow_le_pow_right (by norm_num) (Nat.mod_lt _ (d_pos p)).le)
  have onePass := uCircO_pass (e := e') (h := fun p => distance (d p.1) (d p.1 * d p.1 - (p.2 + 1))) hn.weaken hk.weaken
    (by unfold distance e'; ptime) (hY.pull _ ptree_ext)
  exact UCircO.iterate (hd.mulNat hd) (by ptime) (fun a => passes (fun y : (Fin (k a) → F2) × Y a => num y.1) (d a)) _ UProj.id
    (onePass.inputs (fun _ => Prod.snd) UProj.id.snd) fun _ _ _ => rfl

end Complexity
