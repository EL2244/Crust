import NumberPartitioning.WorstCase.Basic

/-!
# Step 5: differencing

Given many short integer vectors, we look for a signed sum of some of them that vanishes. A signed sum that has been through
`j` rounds has `2 ^ j` terms, and is zero on its first `cleared j` coordinates. Two such sums that agree on the next block of
coordinates are replaced by their difference, until no such pair is left. A block is so short that it takes at most `2 ^ L`
values, so few sums get stuck in each round, and one gets through `L` rounds.
-/

noncomputable section
namespace NumberPartitioning.WorstCase
open Finset

/-! ## How many coordinates are cleared -/

/-- In round `j` an entry has `j + b` bits, so `L` bits cover `⌊L / (j + b)⌋` coordinates. -/
def cleared (L b j : ℕ) : ℕ := ∑ t ∈ range j, L / (t + b)

theorem cleared_mono {L b j j' : ℕ} (le : j ≤ j') : cleared L b j ≤ cleared L b j' := sum_le_sum_of_subset (range_mono le)

/-- While the length of the entries doubles, `L / 2` coordinates are cleared. -/
theorem exists_le_cleared {L b : ℕ} (hb : 0 < b) (i : ℕ) (divides : b * 2 ^ i ∣ L) :
    ∃ j, j + b = b * 2 ^ i ∧ i * L ≤ 2 * cleared L b j := by
  induction i with
  | zero => exact ⟨0, by simp⟩
  | succ i ih =>
    rw [pow_succ, ← mul_assoc] at divides ⊢
    obtain ⟨j, length, before⟩ := ih (Dvd.dvd.trans ⟨2, rfl⟩ divides)
    obtain ⟨w, hL⟩ := divides
    rw [← length] at hL ⊢
    have each : ∀ t ∈ range (j + b), w ≤ L / (j + t + b) := fun t ht => (Nat.le_div_iff_mul_le (by omega)).2 <| by
      rw [hL, mul_comm]
      exact Nat.mul_le_mul_right w (by have := mem_range.1 ht; omega)
    have more := sum_le_sum each
    rw [sum_const, card_range, smul_eq_mul] at more
    refine ⟨j + (j + b), by omega, ?_⟩
    rw [cleared, sum_range_add, ← cleared]
    linarith

theorem le_cleared {L b a : ℕ} (hb : 0 < b) (hL : L = b * 4 ^ a) : a * L ≤ cleared L b L := by
  have power : b * 2 ^ (2 * a) = L := by rw [hL, pow_mul]; rfl
  obtain ⟨j, length, many⟩ := exists_le_cleared hb (2 * a) (dvd_of_eq power)
  have := cleared_mono (L := L) (b := b) (show j ≤ L by omega)
  linarith

/-! ## Disjoint signed sums -/

variable {n r K : ℕ}

/-- Each vector is given the name of the signed sum that it belongs to, and a sign. -/
abbrev Grouping (n : ℕ) : Type := Fin n → Fin n × Bool

/-- At the start every vector is a sum by itself. -/
def singletons : Grouping n := fun o => (o, false)

/-- Subtracts the sum `a'` from the sum `a`. -/
def subtract (g : Grouping n) (a a' : Fin n) : Grouping n := fun o => if (g o).1 = a' then (a, !(g o).2) else g o

variable (L b : ℕ) (T : Finset (Fin n)) (v : Fin n → Fin r → Coeff K)

/-- The terms of the sum `a`. Only the vectors in `T` take part. -/
def terms (g : Grouping n) (a : Fin n) : Finset (Fin n) := {o ∈ T | (g o).1 = a}

/-- Coordinate `i` of the sum `a`. -/
def total (g : Grouping n) (a : Fin n) (i : Fin r) : ℤ := ∑ o ∈ terms T g a, (sign (g o).2).val * (v o i).val

/-- The names of the sums that have terms. -/
def names (g : Grouping n) : Finset (Fin n) := T.image fun o => (g o).1

/-- Two sums have been through the same rounds, and agree up to the end of the next block. -/
@[mk_iff] structure Match (g : Grouping n) (a a' : Fin n) : Prop where
  ne : a ≠ a'
  left : a ∈ names T g
  right : a' ∈ names T g
  card_eq : #(terms T g a) = #(terms T g a')
  agree : ∀ i : Fin r, i.val < cleared L b (Nat.log 2 #(terms T g a) + 1) → total T v g a i = total T v g a' i

/-- Replaces a pair of matching sums by their difference, if there is such a pair. -/
def pairOff (g : Grouping n) : Grouping n :=
  (firstWith fun p : Fin n × Fin n => Match L b T v g p.1 p.2).elim g fun p => subtract g p.1 p.2

/-- The signs of the first sum that vanishes. -/
def vanishingSigns (g : Grouping n) : Fin n → Coeff 1 :=
  (firstWith fun a => a ∈ names T g ∧ ∀ i, total T v g a i = 0).elim (fun _ => 0) fun a o =>
    if o ∈ terms T g a then sign (g o).2 else 0

/-- **Differencing.** Each step leaves one sum fewer, so `n` steps are enough. -/
def differencing : Fin n → Coeff 1 := vanishingSigns T v ((pairOff L b T v)^[n] singletons)

/-- Every sum has been through some number `j` of rounds. -/
def InRounds (g : Grouping n) : Prop :=
  ∀ a ∈ names T g, ∃ j, #(terms T g a) = 2 ^ j ∧ ∀ i : Fin r, i.val < cleared L b j → total T v g a i = 0

variable {L b T v} {g : Grouping n} {a a' : Fin n}

theorem abs_total_le (i : Fin r) : |total T v g a i| ≤ #(terms T g a) * K :=
  calc _ ≤ ∑ _o ∈ terms T g a, (K : ℤ) := (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun o _ => by
        rw [abs_mul, abs_val_sign, one_mul]
        exact (v o i).abs_val_le
    _ = _ := by simp

/-! ## One subtraction -/

theorem names_subtract (h : Match L b T v g a a') : names T (subtract g a a') ⊆ (names T g).erase a' := by
  refine image_subset_iff.2 fun o ho => ?_
  unfold subtract
  split_ifs with moved
  exacts [mem_erase.2 ⟨h.ne, h.left⟩, mem_erase.2 ⟨moved, mem_image_of_mem _ ho⟩]

theorem sum_terms_subtract {M : Type} [AddCommMonoid M] (f : Fin n → Bool → M) {c : Fin n} (ne : c ≠ a') :
    ∑ o ∈ terms T (subtract g a a') c, f o (subtract g a a' o).2 =
      ∑ o ∈ terms T g c, f o (g o).2 + ∑ o ∈ terms T g a', if a = c then f o (!(g o).2) else 0 := by
  simp only [terms, sum_filter, ← sum_add_distrib]
  exact sum_congr rfl fun o _ => by by_cases moved : (g o).1 = a' <;> simp [subtract, moved, ne.symm]

theorem InRounds.subtract (rounds : InRounds L b T v g) (h : Match L b T v g a a') : InRounds L b T v (subtract g a a') := by
  intro c hc
  obtain ⟨ne, hc⟩ := mem_erase.1 (names_subtract h hc)
  obtain ⟨j, size, zero⟩ := rounds c hc
  have count := sum_terms_subtract (T := T) (g := g) (a := a) (fun _ _ => 1) ne
  have value (i : Fin r) := sum_terms_subtract (T := T) (g := g) (a := a) (fun o s => (sign s).val * (v o i).val) ne
  rw [← card_eq_sum_ones, ← card_eq_sum_ones] at count
  rcases eq_or_ne a c with rfl | other
  · refine ⟨j + 1, by simp [count, ← h.card_eq, size, pow_succ, mul_two], fun i hi => (value i).trans ?_⟩
    have agree := h.agree i (by rwa [size, Nat.log_pow one_lt_two])
    simp only [ite_true, val_sign_not, neg_mul, sum_neg_distrib]
    exact add_neg_eq_zero.2 agree
  · refine ⟨j, by simp [count, other, size], fun i hi => (value i).trans ?_⟩
    simp only [ite_eq_right other, sum_const_zero, add_zero]
    exact zero i hi

/-! ## The end of the loop -/

theorem inRounds_singletons : InRounds L b T v singletons := fun a ha =>
  have mem : a ∈ T := by simpa [names, singletons] using ha
  ⟨0, card_eq_one.2 ⟨a, (filter_eq' T a).trans (ite_eq_left mem)⟩, by simp [cleared]⟩

/-- After `t` steps, either no two sums match or there are `t` sums fewer. -/
theorem iterate_pairOff (t : ℕ) (hg : (pairOff L b T v)^[t] singletons = g) :
    InRounds L b T v g ∧ ∀ a a', Match L b T v g a a' → #(names T g) + t ≤ n := by
  induction t generalizing g with
  | zero => exact ⟨hg ▸ inRounds_singletons, fun _ _ _ => by simpa using card_le_univ (names T g)⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply'] at hg
    generalize (pairOff L b T v)^[t] singletons = g₀ at hg ih
    obtain ⟨rounds, fewer⟩ := ih rfl
    by_cases found : ∃ p : Fin n × Fin n, Match L b T v g₀ p.1 p.2
    · obtain ⟨p, first, h⟩ := exists_firstWith found
      obtain rfl : subtract g₀ p.1 p.2 = g := by rwa [pairOff, first] at hg
      have := (card_le_card (names_subtract h)).trans_lt (card_erase_lt_of_mem h.right)
      exact ⟨rounds.subtract h, fun _ _ _ => by have := fewer _ _ h; omega⟩
    · obtain rfl : g₀ = g := by rwa [pairOff, firstWith_eq_none found] at hg
      exact ⟨rounds, fun a a' h => (found ⟨(a, a'), h⟩).elim⟩

/-- The sums that are stuck after `j` rounds differ on the next block, so there are at most `2 ^ L` of them. -/
theorem card_stuck_le (hK : 2 * K < 2 ^ b) (rounds : InRounds L b T v g) (stuck : ∀ a a', ¬Match L b T v g a a') (j : ℕ) :
    #{a ∈ names T g | #(terms T g a) = 2 ^ j} ≤ 2 ^ L := by
  let block (a : Fin n) (t : Fin (L / (j + b))) : Coeff (2 ^ j * K) :=
    if h : cleared L b j + t < r then .ofInt _ (total T v g a ⟨_, h⟩) else 0
  have zero {a : Fin n} (ha : a ∈ names T g) (size : #(terms T g a) = 2 ^ j) :
      ∀ i : Fin r, i.val < cleared L b j → total T v g a i = 0 := by
    obtain ⟨j', size', zero⟩ := rounds a ha
    rwa [Nat.pow_right_injective le_rfl (size.symm.trans size')]
  have read {a : Fin n} (size : #(terms T g a) = 2 ^ j) (t : Fin (L / (j + b))) (h : cleared L b j + t < r) :
      total T v g a ⟨_, h⟩ = (block a t).val := by
    simp only [block, dite_eq_left h]
    exact (Coeff.val_ofInt (by simpa [size] using abs_total_le (T := T) (v := v) (g := g) (a := a) ⟨_, h⟩)).symm
  calc _ ≤ #(univ : Finset (Fin (L / (j + b)) → Coeff (2 ^ j * K))) := by
        refine card_le_card_of_injOn block (fun _ _ => mem_coe.2 (mem_univ _)) fun a ha a' ha' same => ?_
        obtain ⟨ha, size⟩ := mem_filter.1 (mem_coe.1 ha)
        obtain ⟨ha', size'⟩ := mem_filter.1 (mem_coe.1 ha')
        refine by_contra fun ne => stuck a a' ⟨ne, ha, ha', size.trans size'.symm, fun ⟨i, hi⟩ before => ?_⟩
        rcases lt_or_ge i (cleared L b j) with early | late
        · rw [zero ha size _ early, zero ha' size' _ early]
        · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le late
          rw [size, Nat.log_pow one_lt_two, show cleared L b (j + 1) = cleared L b j + _ from sum_range_succ _ j] at before
          have ht : t < L / (j + b) := Nat.lt_of_add_lt_add_left before
          rw [read size ⟨t, ht⟩ hi, read size' ⟨t, ht⟩ hi, same]
    _ = (2 * (2 ^ j * K) + 1) ^ (L / (j + b)) := by simp
    _ ≤ (2 ^ (j + b)) ^ (L / (j + b)) := Nat.pow_le_pow_left (by
        rw [pow_add, mul_left_comm]; exact Nat.mul_lt_mul_of_pos_left hK (Nat.two_pow_pos j)) _
    _ ≤ 2 ^ L := by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (Nat.mul_div_le _ _)

/-- The sums that are stuck before round `L` cannot hold all the vectors. -/
theorem exists_vanishing_sum (hK : 2 * K < 2 ^ b) (hr : r ≤ cleared L b L) (many : 8 ^ L ≤ #T) (rounds : InRounds L b T v g)
    (stuck : ∀ a a', ¬Match L b T v g a a') : ∃ a, a ∈ names T g ∧ ∀ i, total T v g a i = 0 := by
  by_contra none
  have cover : T ⊆ (range L).biUnion fun j => {a ∈ names T g | #(terms T g a) = 2 ^ j}.biUnion (terms T g) := fun o ho => by
    have named : (g o).1 ∈ names T g := mem_image_of_mem _ ho
    obtain ⟨j, size, zero⟩ := rounds _ named
    have early : j < L := lt_of_not_ge fun late =>
      none ⟨_, named, fun i => zero i (i.2.trans_le (hr.trans (cleared_mono late)))⟩
    exact mem_biUnion.2 ⟨j, mem_range.2 early, mem_biUnion.2 ⟨_, mem_filter.2 ⟨named, size⟩, mem_filter.2 ⟨ho, rfl⟩⟩⟩
  have round (j : ℕ) : #({a ∈ names T g | #(terms T g a) = 2 ^ j}.biUnion (terms T g)) ≤ 2 ^ L * 2 ^ j :=
    (card_biUnion_le_card_mul _ _ _ fun a ha => (mem_filter.1 ha).2.le).trans
      (Nat.mul_le_mul_right _ (card_stuck_le hK rounds stuck j))
  refine many.not_gt ?_
  calc #T ≤ ∑ _j ∈ range L, 2 ^ L * 2 ^ L := (card_le_card cover).trans <| card_biUnion_le.trans <| sum_le_sum fun j hj =>
        (round j).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (mem_range.1 hj).le))
    _ = L * (2 ^ L * 2 ^ L) := by simp
    _ < 2 ^ L * (2 ^ L * 2 ^ L) := Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)
    _ = 8 ^ L := by rw [← mul_pow, ← mul_pow]; rfl

/-- **Step 5.** Among `2 ^ (3 L)` vectors with `r` entries of `b` bits, differencing finds a vanishing signed sum, provided
that `L` rounds clear `r` coordinates. -/
theorem differencing_finds_signs (v : Fin n → Fin r → Coeff K) (hK : 2 * K < 2 ^ b) (hr : r ≤ cleared L b L)
    (many : 8 ^ L ≤ #T) : (∃ o, (differencing L b T v o).val ≠ 0) ∧ (∀ o ∉ T, differencing L b T v o = 0) ∧
      ∀ i, ∑ o, (differencing L b T v o).val * (v o i).val = 0 := by
  unfold differencing
  generalize hg : (pairOff L b T v)^[n] singletons = g
  obtain ⟨rounds, fewer⟩ := iterate_pairOff n hg
  have stuck (a a' : Fin n) (h : Match L b T v g a a') : False := by
    have := card_pos.2 ⟨a, h.left⟩
    have := fewer a a' h
    omega
  obtain ⟨a, first, named, zero⟩ := exists_firstWith (exists_vanishing_sum hK hr many rounds stuck)
  obtain ⟨o, ho, name⟩ := mem_image.1 named
  simp only [vanishingSigns, first, Option.elim]
  refine ⟨⟨o, ?_⟩, fun o ho => ite_eq_right fun h => ho (mem_filter.1 h).1, fun i => Eq.trans ?_ (zero i)⟩
  · rw [ite_eq_left (show o ∈ terms T g a from mem_filter.2 ⟨ho, name⟩)]
    exact val_sign_ne_zero _
  · rw [← sum_subset (subset_univ (terms T g a)) fun o _ ho => by simp [ho]]
    exact sum_congr rfl fun o ho => by rw [ite_eq_left ho]

end NumberPartitioning.WorstCase
