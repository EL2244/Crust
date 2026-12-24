import Shared.Complexity.Circuit.Bool

/-!
# Batcher's bitonic sorting network

A layer of the network is given by a mask `m`. It compares position `i` with position `i xor m`, and puts the smaller key at the
smaller position. For up to `2 ^ k` items there are `k (k + 1) / 2` layers. As usual, it is enough to follow sequences of zeros
and ones, which are written here as predicates on the positions.
-/

namespace Complexity.Batcher

/-- The layers that sort a bitonic sequence of length `2 ^ k`. -/
def cleaners : ℕ → List ℕ
  | 0 => []
  | k + 1 => 2 ^ k :: cleaners k

/-- The whole network: sort both halves, compare each position with its mirror image, and clean both halves. -/
def masks : ℕ → List ℕ
  | 0 => []
  | k + 1 => masks k ++ (2 ^ (k + 1) - 1) :: cleaners k

theorem length_cleaners (k : ℕ) : (cleaners k).length = k := by induction k <;> simp [cleaners, *]

theorem two_mul_length_masks (k : ℕ) : 2 * (masks k).length = k * (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [masks, List.length_append, Nat.mul_add, ih, List.length_cons, length_cleaners]; ring

theorem length_masks_le (k : ℕ) : (masks k).length ≤ k ^ 2 := by
  have := two_mul_length_masks k
  have := Nat.le_mul_self k
  rw [Nat.mul_succ] at *
  rw [Nat.pow_two]
  omega

theorem lt_of_mem_cleaners {k : ℕ} : ∀ m ∈ cleaners k, m < 2 ^ k := by
  induction k with
  | zero => nofun
  | succ k ih =>
    have := Nat.two_pow_pos k
    exact List.forall_mem_cons.2 ⟨by omega, fun m hm => by have := ih m hm; omega⟩

theorem lt_of_mem_masks {k : ℕ} : ∀ m ∈ masks k, m < 2 ^ k := by
  induction k with
  | zero => nofun
  | succ k ih =>
    have := Nat.two_pow_pos k
    exact List.forall_mem_append.2 ⟨fun m hm => by have := ih m hm; omega,
      List.forall_mem_cons.2 ⟨by omega, fun m hm => by have := lt_of_mem_cleaners m hm; omega⟩⟩

/-! ## Zeros and ones -/

/-- One layer. -/
def step (m : ℕ) (b : ℕ → Prop) (i : ℕ) : Prop := if i ≤ i ^^^ m then b i ∧ b (i ^^^ m) else b i ∨ b (i ^^^ m)

/-- Several layers. -/
def run (ms : List ℕ) (b : ℕ → Prop) : ℕ → Prop := ms.foldl (fun b m => step m b) b

variable {k n : ℕ} {ms : List ℕ} {b b' : ℕ → Prop}

theorem two_pow_xor {i : ℕ} (h : i < 2 ^ k) : 2 ^ k ^^^ i = 2 ^ k + i := Nat.eq_of_testBit_eq fun j => by
  have := Nat.testBit_two_pow_mul_add 1 h j
  rw [Nat.mul_one] at this
  rw [this, Nat.testBit_xor, Nat.testBit_two_pow]
  split_ifs with lt
  · simp [lt.ne']
  · rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 lt))), Bool.xor_false,
      ← Nat.pow_zero 2, Nat.testBit_two_pow]
    exact decide_eq_decide.2 (by omega)

theorem xor_two_pow_sub_one {i : ℕ} (h : i < 2 ^ k) : i ^^^ (2 ^ k - 1) = 2 ^ k - (i + 1) := Nat.eq_of_testBit_eq fun j => by
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_succ h]
  by_cases lt : j < k
  · simp [lt]
  · simp [lt, Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 lt)))]

/-- What a comparator does. -/
theorem step_pair {m i j : ℕ} (h : i ^^^ m = j) (lt : i < j) : (step m b i ↔ b i ∧ b j) ∧ (step m b j ↔ b i ∨ b j) := by
  have h' : j ^^^ m = i := h ▸ Nat.xor_xor_cancel_right i m
  simp [step, h, h', lt.le, not_le.2 lt, or_comm]

/-- Small masks treat the second half as they treat the first. -/
theorem run_shift (small : ∀ m ∈ ms, m < 2 ^ k) (h : ∀ i < 2 ^ k, (b (2 ^ k + i) ↔ b' i)) :
    ∀ i < 2 ^ k, (run ms b (2 ^ k + i) ↔ run ms b' i) := by
  induction ms generalizing b b' with
  | nil => exact h
  | cons m ms ih =>
    refine ih (b := step m b) (b' := step m b') (fun m hm => small m (by simp [hm])) fun i hi => ?_
    have lt := Nat.xor_lt_two_pow hi (small m (by simp))
    have : (2 ^ k + i) ^^^ m = 2 ^ k + (i ^^^ m) := by rw [← two_pow_xor hi, ← two_pow_xor lt, Nat.xor_assoc]
    simp only [step, this, Nat.add_le_add_iff_left, h i hi, h _ lt]

theorem run_const {c : Prop} (small : ∀ m ∈ ms, m < 2 ^ k) (h : ∀ i < 2 ^ k, (b i ↔ c)) : ∀ i < 2 ^ k, (run ms b i ↔ c) := by
  induction ms generalizing b with
  | nil => exact h
  | cons m ms ih =>
    refine ih (b := step m b) (fun m hm => small m (by simp [hm])) fun i hi => ?_
    simp [step, h i hi, h _ (Nat.xor_lt_two_pow hi (small m (by simp)))]

/-- Among the first `n` positions, the zeros come before the ones. -/
def Sorted (n : ℕ) (b : ℕ → Prop) : Prop := ∃ p, ∀ i < n, (b i ↔ p ≤ i)

/-- Among the first `n` positions, the ones or the zeros form an interval. -/
def Bitonic (n : ℕ) (b : ℕ → Prop) : Prop :=
  ∃ l r, (∀ i < n, (b i ↔ l ≤ i ∧ i < r)) ∨ ∀ i < n, (b i ↔ ¬(l ≤ i ∧ i < r))

/-- Both halves are bitonic, and nothing in the first exceeds anything in the second. -/
def Split (n : ℕ) (b : ℕ → Prop) : Prop :=
  Bitonic n b ∧ Bitonic n (fun i => b (n + i)) ∧ ∀ i < n, ∀ j < n, b i → b (n + j)

theorem Bitonic.split (h : Bitonic (2 ^ (k + 1)) b) : Split (2 ^ k) (step (2 ^ k) b) := by
  have pair (i) (hi : i < 2 ^ k) := step_pair (b := b) ((Nat.xor_comm ..).trans (two_pow_xor hi)) (by omega)
  rw [Nat.pow_succ] at h
  generalize step (2 ^ k) b = c at *
  generalize 2 ^ k = n at *
  obtain ⟨l, r, h | h⟩ := h
  all_goals
    have low (i) (hi : i < n) := (pair i hi).1.trans (and_congr (h i (by omega)) (h (n + i) (by omega)))
    have high (i) (hi : i < n) := (pair i hi).2.trans (or_congr (h i (by omega)) (h (n + i) (by omega)))
    refine ⟨?_, ?_, fun i hi j hj => by rw [low i hi, high j hj]; omega⟩
  · exact ⟨l, r - n, .inl fun i hi => (low i hi).trans (by omega)⟩
  · by_cases first : r ≤ n
    · exact ⟨l, r, .inl fun i hi => (high i hi).trans (by omega)⟩
    by_cases second : n ≤ l
    · exact ⟨l - n, r - n, .inl fun i hi => (high i hi).trans (by omega)⟩
    · exact ⟨r - n, l, .inr fun i hi => (high i hi).trans (by omega)⟩
  · by_cases first : r ≤ n
    · exact ⟨l, r, .inr fun i hi => (low i hi).trans (by omega)⟩
    by_cases second : n ≤ l
    · exact ⟨l - n, r - n, .inr fun i hi => (low i hi).trans (by omega)⟩
    · exact ⟨r - n, l, .inl fun i hi => (low i hi).trans (by omega)⟩
  · exact ⟨l, r - n, .inr fun i hi => (high i hi).trans (by omega)⟩

theorem Sorted.split (h : Sorted (2 ^ k) b) (h' : Sorted (2 ^ k) fun i => b (2 ^ k + i)) :
    Split (2 ^ k) (step (2 ^ (k + 1) - 1) b) := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := h'
  have pair (i j) (sum : i + j + 1 = 2 ^ k) := step_pair (b := b) (j := 2 ^ k + j)
    ((xor_two_pow_sub_one (k := k + 1) (i := i) (by omega)).trans (by omega)) (by omega)
  generalize step (2 ^ (k + 1) - 1) b = c at *
  generalize 2 ^ k = n at *
  have low (i) (hi : i < n) := (pair i (n - 1 - i) (by omega)).1.trans (and_congr (hp i hi) (hq _ (by omega)))
  have high (j) (hj : j < n) := (pair (n - 1 - j) j (by omega)).2.trans (or_congr (hp _ (by omega)) (hq j hj))
  exact ⟨⟨p, n - q, .inl fun i hi => (low i hi).trans (by omega)⟩, ⟨n - p, q, .inr fun i hi => (high i hi).trans (by omega)⟩,
    fun i hi j hj => by rw [low i hi, high j hj]; omega⟩

/-- One of the two halves is constant, so it is enough to sort each. -/
theorem Split.sorted_of (h : Split (2 ^ k) b) (sorts : ∀ b, Bitonic (2 ^ k) b → Sorted (2 ^ k) (run (cleaners k) b)) :
    Sorted (2 ^ (k + 1)) (run (cleaners k) b) := by
  obtain ⟨p, hp⟩ := sorts _ h.1
  obtain ⟨q, hq⟩ := sorts _ h.2.1
  have shift := run_shift (b := b) (lt_of_mem_cleaners (k := k)) fun _ _ => .rfl
  by_cases one : ∃ i < 2 ^ k, b i
  · obtain ⟨i, hi, hb⟩ := one
    have high := run_const (b := fun j => b (2 ^ k + j)) lt_of_mem_cleaners fun j hj => iff_true_intro (h.2.2 i hi j hj hb)
    refine ⟨min p (2 ^ k), fun j hj => ?_⟩
    rcases lt_or_ge j (2 ^ k) with lt | le
    · exact (hp j lt).trans (by omega)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
      exact iff_of_true ((shift j (by omega)).2 ((high j (by omega)).2 trivial)) (by omega)
  · have low := run_const (b := b) (k := k) lt_of_mem_cleaners fun j hj => iff_false_intro fun hb => one ⟨j, hj, hb⟩
    refine ⟨2 ^ k + q, fun j hj => ?_⟩
    rcases lt_or_ge j (2 ^ k) with lt | le
    · exact iff_of_false (low j lt).1 (by omega)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
      exact ((shift j (by omega)).trans (hq j (by omega))).trans (by omega)

theorem Bitonic.sorted (h : Bitonic (2 ^ k) b) : Sorted (2 ^ k) (run (cleaners k) b) := by
  induction k generalizing b with
  | zero => by_cases h0 : b 0; exacts [⟨0, by simp [run, cleaners, h0]⟩, ⟨1, by simp [run, cleaners, h0]⟩]
  | succ k ih => exact h.split.sorted_of fun _ => ih

theorem sorted_run (k : ℕ) (b : ℕ → Prop) : Sorted (2 ^ k) (run (masks k) b) := by
  induction k generalizing b with
  | zero => by_cases h0 : b 0; exacts [⟨0, by simp [run, masks, h0]⟩, ⟨1, by simp [run, masks, h0]⟩]
  | succ k ih =>
    obtain ⟨q, hq⟩ := ih fun i => b (2 ^ k + i)
    rw [run, masks, List.foldl_append]
    exact ((ih b).split ⟨q, fun i hi => (run_shift lt_of_mem_masks (fun _ _ => .rfl) i hi).trans (hq i hi)⟩).sorted_of
      fun _ => Bitonic.sorted

/-! ## Items with keys -/

variable {β K : Type} [LinearOrder K]

/-- The position with which `i` is compared. A position whose partner is missing is left alone. -/
def partner (m : ℕ) (i : Fin n) : Fin n := if h : i.val ^^^ m < n then ⟨i.val ^^^ m, h⟩ else i

@[simp] theorem partner_partner (m : ℕ) (i : Fin n) : partner m (partner m i) = i := by
  by_cases h : i.val ^^^ m < n <;> simp [partner, h]

/-- One layer of comparators. -/
def layer (key : β → K) (m : ℕ) (x : Fin n → β) (i : Fin n) : β :=
  if key (x (max i (partner m i))) < key (x (min i (partner m i))) then x (partner m i) else x i

/-- The sorting network on `n` items. -/
def sort (key : β → K) (x : Fin n → β) : Fin n → β := (masks (Nat.clog 2 n)).foldl (fun x m => layer key m x) x

theorem layer_perm (key : β → K) (m : ℕ) (x : Fin n → β) : ∃ σ : Equiv.Perm (Fin n), layer key m x = x ∘ σ := by
  let σ (i : Fin n) := if key (x (max i (partner m i))) < key (x (min i (partner m i))) then partner m i else i
  have inv (i) : σ (σ i) = i := by
    by_cases h : key (x (max i (partner m i))) < key (x (min i (partner m i)))
    · rw [show σ i = partner m i from ite_eq_left h]
      exact (ite_eq_left (by rwa [partner_partner, max_comm, min_comm])).trans (partner_partner m i)
    · rw [show σ i = i from ite_eq_right h]
      exact ite_eq_right h
  exact ⟨⟨σ, σ, inv, inv⟩, funext fun i => (apply_ite x ..).symm⟩

/-- The network permutes the items. -/
theorem sort_perm (key : β → K) (x : Fin n → β) : ∃ σ : Equiv.Perm (Fin n), sort key x = x ∘ σ := by
  unfold sort
  induction masks (Nat.clog 2 n) generalizing x with
  | nil => exact ⟨.refl _, rfl⟩
  | cons m ms ih =>
    obtain ⟨σ, hσ⟩ := layer_perm key m x
    obtain ⟨τ, hτ⟩ := ih (layer key m x)
    exact ⟨τ.trans σ, hτ.trans (congrArg (· ∘ τ) hσ)⟩

/-- **The network sorts.** Mark the keys from some value on, and the missing positions, with ones. -/
theorem sort_monotone (key : β → K) (x : Fin n → β) : Monotone fun i => key (sort key x i) := by
  intro i j le
  generalize hθ : key (sort key x i) = θ
  let mark (x : Fin n → β) (i : ℕ) : Prop := ∀ h : i < n, θ ≤ key (x ⟨i, h⟩)
  have one (m x) : mark (layer key m x) = step m (mark x) := by
    funext i
    by_cases hi : i < n
    · by_cases hj : i ^^^ m < n
      · simp only [mark, step, layer, partner, hi, hj, forall_true_left, dite_true, max_def, min_def, Fin.mk_le_mk, eq_iff_iff]
        split_ifs with _ h h
        exacts [⟨fun k => ⟨k.trans h.le, k⟩, And.right⟩, ⟨fun k => ⟨k, k.trans (not_lt.1 h)⟩, And.left⟩,
          ⟨.inr, fun k => k.elim (·.trans h.le) id⟩, ⟨.inl, fun k => k.elim id (·.trans (not_lt.1 h))⟩]
      · simp [mark, step, layer, partner, hi, hj, show i ≤ i ^^^ m by omega]
    · by_cases le : i ≤ i ^^^ m
      · simp [mark, step, hi, show ¬i ^^^ m < n by omega]
      · simp [mark, step, hi, le]
  have all : mark (sort key x) = run (masks (Nat.clog 2 n)) (mark x) := (List.foldl_hom mark fun x m => (one m x).symm).symm
  obtain ⟨p, hp⟩ := all ▸ sorted_run (Nat.clog 2 n) (mark x)
  have fits : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
  exact hθ.le.trans ((hp j (j.2.trans_le fits)).2 (((hp i (i.2.trans_le fits)).1 fun _ => hθ.ge).trans le) j.2)

/-- **Sorting takes `n log² n` comparisons in a circuit.** -/
theorem hasCirc_sort [Bits β] {key : β → K} {c : ℕ} (h : HasCirc (fun p : β × β => decide (key p.1 < key p.2)) c) (n : ℕ) :
    HasCirc (sort key : (Fin n → β) → Fin n → β) (Nat.clog 2 n ^ 2 * (n * (c + 3 * len β))) := by
  have one (m) : HasCirc (layer key m : (Fin n → β) → Fin n → β) (n * (c + 3 * len β)) := by
    have read (i : Fin n) : IsProj fun x : Fin n → β => x i := .apply i
    exact (HasCirc.pi_const fun i => (h.comp_proj ((read (max i (partner m i))).prodMk (read (min i (partner m i))))).ifThenElse
      ((read (partner m i)).hasCirc (s := 0)) ((read i).hasCirc (s := 0))).mono (by simp)
  refine HasCirc.mono ?_ (Nat.mul_le_mul_right _ (length_masks_le _))
  unfold sort
  induction masks (Nat.clog 2 n) with
  | nil => exact IsProj.id.hasCirc
  | cons m ms ih => exact (ih.comp (one m)).mono (Nat.succ_mul ..).ge

end Complexity.Batcher
