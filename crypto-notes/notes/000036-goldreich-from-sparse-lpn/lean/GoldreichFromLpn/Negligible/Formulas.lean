import Mathlib

/-!
# Numbers that behave like independent transcendentals

Few values are polynomials of low degree in a few parameters. So numbers that grow as fast as `2 ^ E ^ i` cannot all be
such polynomials, even modulo a large prime, unless there are nearly as many parameters as numbers. This is the counting
argument behind Strassen's polynomials that are hard to compute.
-/

noncomputable section
namespace GoldreichFromLpn
open Finset

variable {F ι : Type} [CommRing F]

/-- `z` is a polynomial in the members of `A`, of degree at most `L` and with at most `2 ^ L` terms. -/
inductive Expressible (A : Finset F) : ℕ → F → Prop
  | zero {L} : Expressible A L 0
  | one {L} : Expressible A L 1
  | mem {a} : a ∈ A → Expressible A 1 a
  | add {L x y} : Expressible A L x → Expressible A L y → Expressible A (L + 1) (x + y)
  | mul {L L' x y} : Expressible A L x → Expressible A L' y → Expressible A (L + L') (x * y)
  | mono {L L' x} : Expressible A L x → L ≤ L' → Expressible A L' x

namespace Expressible
variable {A A' : Finset F} {L : ℕ} {x y z : F}

theorem subset (h : Expressible A L z) (sub : A ⊆ A') : Expressible A' L z := by
  induction h with
  | zero => exact .zero
  | one => exact .one
  | mem h => exact .mem (sub h)
  | add _ _ hx hy => exact hx.add hy
  | mul _ _ hx hy => exact hx.mul hy
  | mono _ le h => exact h.mono le

theorem sub (minus : -1 ∈ A) (hx : Expressible A L x) (hy : Expressible A L y) : Expressible A (L + 2) (x - y) := by
  simpa [sub_eq_add_neg] using (hx.mono L.le_succ).add (hy.mul (.mem minus))

theorem pow (h : x ∈ A) : ∀ k, Expressible A k (x ^ k)
  | 0 => (pow_zero x).symm ▸ .one
  | k + 1 => (pow_succ x k).symm ▸ (pow h k).mul (.mem h)

theorem sum {s : Finset ι} {f : ι → F} (h : ∀ i ∈ s, Expressible A L (f i)) :
    Expressible A (L + #s) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact .zero
  | insert i s new ih =>
    rw [sum_insert new, card_insert_of_notMem new]
    exact ((h i (mem_insert_self ..)).mono (Nat.le_add_right ..)).add (ih fun j mem => h j (mem_insert_of_mem mem))

/-- Multiplying out. -/
theorem exists_terms (h : Expressible A L z) : ∃ terms : List F, terms.length ≤ 2 ^ L ∧ terms.sum = z ∧
    ∀ m ∈ terms, ∃ e : F → ℕ, (∀ a, e a ≤ L) ∧ ∏ a ∈ A, a ^ e a = m := by
  classical
  induction h with
  | zero => exact ⟨[], by simp⟩
  | one => exact ⟨[1], Nat.one_le_two_pow, by simp, List.forall_mem_singleton.2 ⟨0, by simp⟩⟩
  | @mem a h =>
    exact ⟨[a], by simp, by simp, List.forall_mem_singleton.2 ⟨fun b => if b = a then 1 else 0, by grind, by simp [h]⟩⟩
  | add _ _ hx hy =>
    obtain ⟨l, few, rfl, low⟩ := hx
    obtain ⟨l', few', rfl, low'⟩ := hy
    refine ⟨l ++ l', by rw [List.length_append]; omega, List.sum_append, fun m mem => ?_⟩
    obtain ⟨e, le, eq⟩ := (List.mem_append.1 mem).elim (low m) (low' m)
    exact ⟨e, fun a => Nat.le_succ_of_le (le a), eq⟩
  | mul _ _ hx hy =>
    obtain ⟨l, few, rfl, low⟩ := hx
    obtain ⟨l', few', rfl, low'⟩ := hy
    have product (l : List F) : (l.flatMap fun m => l'.map (m * ·)).sum = l.sum * l'.sum := by
      induction l <;> simp [*, add_mul, List.sum_map_mul_left l' fun x => x]
    refine ⟨_, by simpa [pow_add] using Nat.mul_le_mul few few', product l, ?_⟩
    simp only [List.mem_flatMap, List.mem_map]
    rintro _ ⟨m, mem, m', mem', rfl⟩
    obtain ⟨e, le, rfl⟩ := low m mem
    obtain ⟨e', le', rfl⟩ := low' m' mem'
    exact ⟨fun a => e a + e' a, fun a => Nat.add_le_add (le a) (le' a), by simp only [pow_add, prod_mul_distrib]⟩
  | mono _ le h =>
    obtain ⟨l, few, eq, low⟩ := h
    exact ⟨l, few.trans (Nat.pow_le_pow_right two_pos le), eq,
      fun m mem => (low m mem).imp fun e h => ⟨fun a => (h.1 a).trans le, h.2⟩⟩

end Expressible

/-- There are at most `(L + 1) ^ |A|` monomials, and each has a coefficient of at most `L + 1` bits. -/
theorem card_le_of_expressible {A V : Finset F} {L : ℕ} (h : ∀ z ∈ V, Expressible A L z) :
    #V ≤ 2 ^ (L + 1) ^ (#A + 1) := by
  classical
  obtain ⟨M, few, all⟩ : ∃ M : Finset F, #M ≤ (L + 1) ^ #A ∧ ∀ e : F → ℕ, (∀ a, e a ≤ L) → ∏ a ∈ A, a ^ e a ∈ M :=
    ⟨univ.image fun e : A → Fin (L + 1) => ∏ a : A, a.1 ^ (e a).val, card_image_le.trans (by simp), fun e le =>
      mem_image.2 ⟨fun a => ⟨e a, Nat.lt_succ_of_le (le a)⟩, mem_univ _, prod_coe_sort A fun a => a ^ e a⟩⟩
  have covered : V ⊆ univ.image fun k : M → Fin (2 ^ (L + 1)) => ∑ m : M, (k m).val • m.1 := fun z mem => by
    obtain ⟨l, short, rfl, low⟩ := (h z mem).exists_terms
    refine mem_image.2
      ⟨fun m => ⟨l.count m.1, (List.count_le_length.trans short).trans_lt (Nat.pow_lt_pow_succ one_lt_two)⟩,
      mem_univ _, (sum_coe_sort M fun m => l.count m • m).trans (sum_list_count_of_subset l M fun m mem => ?_).symm⟩
    obtain ⟨e, le, rfl⟩ := low m (List.mem_toFinset.1 mem)
    exact all e le
  calc #V ≤ (2 ^ (L + 1)) ^ #M := (card_le_card covered).trans (card_image_le.trans (by simp))
    _ ≤ (2 ^ (L + 1)) ^ (L + 1) ^ #A := Nat.pow_le_pow_right (Nat.two_pow_pos _) few
    _ = _ := by rw [← pow_mul, ← pow_succ']

/-- From the numbers `2 ^ E ^ i`, Horner's rule gives every number below `2 ^ E ^ N`, at a cost that is only linear in
`E`. -/
theorem expressible_of_lt {A : Finset F} {B E N : ℕ} (h : ∀ i < N, Expressible A B (2 ^ E ^ i : F)) :
    ∀ k < 2 ^ E ^ N, Expressible A (N * (E * (B + 1))) ((k : ℕ) : F) := by
  induction N with
  | zero =>
    intro k lt
    obtain rfl | rfl : k = 0 ∨ k = 1 := by rw [pow_zero] at lt; omega
    exacts [Nat.cast_zero (R := F) ▸ .zero, Nat.cast_one (R := F) ▸ .one]
  | succ N ih =>
    have digit := ih fun i lt => h i (Nat.lt_succ_of_lt lt)
    have base : Expressible A B ((2 ^ E ^ N : ℕ) : F) := by simpa using h N N.lt_succ_self
    have pos := Nat.two_pow_pos (E ^ N)
    rw [pow_succ, pow_mul, add_one_mul]
    generalize 2 ^ E ^ N = X, N * (E * (B + 1)) = L at *
    have digits (j : ℕ) : ∀ k < X ^ j, Expressible A (L + j * (B + 1)) ((k : ℕ) : F) := by
      induction j with
      | zero => exact fun k lt => by simpa [Nat.lt_one_iff.1 lt] using .zero
      | succ j ih =>
        intro k lt
        rw [← Nat.div_add_mod k X, Nat.cast_add, Nat.cast_mul]
        exact ((base.mul (ih _ ((Nat.div_lt_iff_lt_mul pos).2 lt))).add
          ((digit _ (Nat.mod_lt k pos)).mono (by omega))).mono (le_of_eq (by ring))
    exact digits E

/-- **`N` fast-growing numbers need at least `N - 1` parameters.** -/
theorem le_card_of_expressible_powers {p B E N : ℕ} {A : Finset (ZMod p)} (large : 2 ^ E ^ N ≤ p)
    (fast : (N * (B + 1) + 1) ^ N < E) (h : ∀ i < N, Expressible A B (2 ^ E ^ i : ZMod p)) : N ≤ #A + 1 := by
  by_contra! few
  have count := card_le_of_expressible (V := (range (2 ^ E ^ N)).image (Nat.cast : ℕ → ZMod p))
    (forall_mem_image.2 fun k mem => expressible_of_lt h k (mem_range.1 mem))
  rw [card_image_of_injOn ((CharP.natCast_injOn_Iio (ZMod p) p).mono (by simpa using large)), card_range,
    Nat.pow_le_pow_iff_right one_lt_two] at count
  have pos : 0 < E := Nat.zero_lt_of_lt fast
  refine count.not_gt ?_
  calc (N * (E * (B + 1)) + 1) ^ (#A + 1) ≤ (E * (N * (B + 1) + 1)) ^ (#A + 1) := Nat.pow_le_pow_left (by linarith) _
    _ < E ^ (#A + 1) * E := by
      rw [mul_pow]
      exact Nat.mul_lt_mul_of_pos_left ((Nat.pow_le_pow_right (Nat.succ_pos _) few.le).trans_lt fast) (Nat.pow_pos pos)
    _ ≤ E ^ N := Nat.pow_le_pow_right pos few

/-- **Gaussian elimination without division.** The solutions of `|K|` independent linear equations are spanned by `|K|`
fewer vectors than there are unknowns, and the entries of these vectors are polynomials in the coefficients of the
equations. -/
theorem exists_expressible_span {F I : Type} [Field F] [Fintype I] {A : Finset F} {L : ℕ} (minus : -1 ∈ A)
    (wide : Fintype.card I + 2 ≤ L) (a : ι → I → F) (K : Finset ι) (entries : ∀ j ∈ K, ∀ i, Expressible A L (a j i))
    (independent : ∀ j ∈ K, ∃ u, a j ⬝ᵥ u ≠ 0 ∧ ∀ j' ∈ K, j' ≠ j → a j' ⬝ᵥ u = 0) :
    ∃ (free : Finset I) (w : I → I → F), #free + #K = Fintype.card I ∧ (∀ i i', Expressible A (4 ^ #K * L) (w i i')) ∧
      ∀ u, (∀ j ∈ K, a j ⬝ᵥ u = 0) → ∃ y : I → F, ∑ i ∈ free, y i • w i = u := by
  classical
  induction K using Finset.induction_on with
  | empty =>
    refine ⟨univ, fun i i' => if i = i' then 1 else 0, rfl, fun i i' => ?_, fun u _ => ⟨u, funext fun i => by simp⟩⟩
    dsimp only
    split_ifs
    exacts [.one, .zero]
  | insert j K new ih =>
    obtain ⟨free, w, count, small, spans⟩ := ih (fun j mem => entries j (mem_insert_of_mem mem)) fun j mem =>
      (independent j (mem_insert_of_mem mem)).imp fun _ h => ⟨h.1, fun j' mem => h.2 j' (mem_insert_of_mem mem)⟩
    have dot (y : I → F) : a j ⬝ᵥ ∑ i ∈ free, y i • w i = ∑ i ∈ free, y i * a j ⬝ᵥ w i := by simp [dotProduct_sum]
    -- Some spanning vector violates the new equation. We use it to correct the others.
    obtain ⟨pivot, mem, ne⟩ : ∃ i ∈ free, a j ⬝ᵥ w i ≠ 0 := by
      obtain ⟨u, violates, solves⟩ := independent j (mem_insert_self ..)
      obtain ⟨y, rfl⟩ := spans u fun j' mem => solves j' (mem_insert_of_mem mem) fun same => new (same ▸ mem)
      rw [dot] at violates
      exact (exists_ne_zero_of_sum_ne_zero violates).imp fun i h => ⟨h.1, right_ne_zero_of_mul h.2⟩
    rw [card_insert_of_notMem new]
    refine ⟨free.erase pivot, fun i i' => a j ⬝ᵥ w pivot * w i i' - a j ⬝ᵥ w i * w pivot i',
      by have := card_erase_add_one mem; omega, fun i i' => ?_, fun u solves => ?_⟩
    · have product (i : I) : Expressible A _ (a j ⬝ᵥ w i) :=
        .sum fun i' _ => (entries j (mem_insert_self ..) i').mul (small i i')
      refine (((product pivot).mul (small i i')).sub minus ((product i).mul (small pivot i'))).mono ?_
      have := Nat.le_mul_of_pos_left L (Nat.pow_pos (n := #K) four_pos)
      rw [card_univ, pow_succ', mul_assoc]
      omega
    · obtain ⟨y, rfl⟩ := spans u fun j' mem => solves j' (mem_insert_of_mem mem)
      have zero := (dot y).symm.trans (solves j (mem_insert_self ..))
      refine ⟨fun i => y i / a j ⬝ᵥ w pivot, funext fun i' => ?_⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      calc _ = ∑ i ∈ free, (y i * w i i' - y i * a j ⬝ᵥ w i * (w pivot i' / a j ⬝ᵥ w pivot)) :=
            (sum_erase _ (by simp)).trans (sum_congr rfl fun i _ => by field_simp)
        _ = _ := by rw [sum_sub_distrib, ← sum_mul, zero, zero_mul, sub_zero]

end GoldreichFromLpn
