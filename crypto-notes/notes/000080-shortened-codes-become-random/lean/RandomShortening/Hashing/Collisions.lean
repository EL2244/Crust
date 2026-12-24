import Shared.Algebra.Codes.Volume
import RandomShortening.Bias.LongSums

/-!
# Shortening hashes a long list (Section 2.1)

Two entries of a list collide when we divide by some rows if their difference is a sum of those rows. There are too few
short sums to matter in a long list, and by Lemma 5.4 long sums behave as they would for uniform vectors. So there are
hardly more collisions than under a truly random hash function, and the list cannot crowd into a small set of buckets.
-/

noncomputable section

namespace RandomShortening

open Finset Module Submodule

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

open Classical in
/-- The number of pairs of entries of `L` that are equal modulo `U`. -/
def collisions (L : Finset V) (U : Submodule F V) : ℝ := ∑ x ∈ L, (#{y ∈ L | x - y ∈ U} : ℝ)

theorem collisions_nonneg (L : Finset V) (U : Submodule F V) : 0 ≤ collisions L U :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

variable [Finite F] [Finite V]

/-- A list with few collisions has few entries in a sparse union `A` of buckets. This is Cauchy–Schwarz. -/
theorem card_sq_le_collisions (L : Finset V) (U : Submodule F V) (A : V → Prop) [DecidablePred A]
    (buckets : ∀ x y, x - y ∈ U → A x → A y) :
    (#{x ∈ L | A x} : ℝ) ^ 2 ≤ (unif V).pr A * ((Nat.card F : ℝ) ^ codim U * collisions L U) := by
  classical
  have symm {x y : V} (h : x - y ∈ U) : y - x ∈ U := neg_sub x y ▸ U.neg_mem h
  have q_pos : (0 : ℝ) < Nat.card F := Nat.cast_pos.2 Nat.card_pos
  set size := (unif V).pr (· ∈ U) with hsize
  have count : (Nat.card F : ℝ) ^ codim U * size = 1 := by
    rw [hsize, pr_unif', natCard_eq_pow_finrank (K := F) (V := U), natCard_eq_pow_finrank (K := F) (V := V),
      ← finrank_add_codim U, pow_add]
    push_cast
    field_simp
  have bucket (x : V) (P : Prop) [Decidable P] :
      (unif V).ex (fun z => if z - x ∈ U ∧ P then 1 else 0) = (if P then 1 else 0) * size := by
    by_cases h : P
    · simp only [h, and_true, ite_true, one_mul, ← Law.pr_eq]
      exact pr_unif_equiv (Equiv.subRight x) (· ∈ U)
    · simp [h]
  let load (z : V) : ℝ := ∑ x ∈ L, if z - x ∈ U then 1 else 0
  have first : (unif V).ex (fun z => (if A z then 1 else 0) * load z) = #{x ∈ L | A x} * size := by
    simp only [load, mul_sum, Law.ex_sum, card_filter, Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun x _ => Eq.trans (Law.ex_congr _ fun z => ?_) ((bucket x (A x)).trans (by simp))
    by_cases h : z - x ∈ U
    · simp [h, show A z ↔ A x from ⟨buckets _ _ h, buckets _ _ (symm h)⟩]
    · simp [h]
  have second : (unif V).ex (fun z => load z ^ 2) = collisions L U * size := by
    simp only [load, sq, sum_mul_sum]
    simp only [Law.ex_sum, collisions, card_filter, Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
      Eq.trans (Law.ex_congr _ fun z => ?_) ((bucket x (x - y ∈ U)).trans (by simp))
    by_cases h : z - x ∈ U
    · simp [h, show z - y ∈ U ↔ x - y ∈ U from sub_add_sub_cancel z x y ▸ U.add_mem_iff_right h]
    · simp [h]
  have third : (unif V).ex (fun z => (if A z then 1 else 0) ^ 2) = (unif V).pr A := by simp [Law.pr_eq]
  have cauchy := (unif V).ex_mul_sq_le (fun z => if A z then 1 else 0) load
  rw [first, second, third] at cauchy
  generalize (Nat.card F : ℝ) ^ codim U = Q at count
  calc (#{x ∈ L | A x} : ℝ) ^ 2 = (#{x ∈ L | A x} * (Q * size)) ^ 2 := by rw [count, mul_one]
    _ = Q ^ 2 * (#{x ∈ L | A x} * size) ^ 2 := by ring
    _ ≤ Q ^ 2 * ((unif V).pr A * (collisions L U * size)) := mul_le_mul_of_nonneg_left cauchy (sq_nonneg Q)
    _ = (unif V).pr A * (Q * collisions L U) := by linear_combination (unif V).pr A * Q * collisions L U * count

open Classical in
omit [Finite V] in
/-- An entry collides with others either through one of the few short sums or through a long one. -/
private theorem card_bucket_le {b : ℕ} (u : Fin b → V) (L : Finset V) (x : V) (w : ℕ) :
    #{y ∈ L | x - y ∈ rowSpan F u} ≤ (b * (Nat.card F - 1) + 1) ^ w +
      #{y ∈ L | ∃ s : Fin b → F, w ≤ hammingNorm s ∧ ∑ i, s i • u i ∈ span F {x - y}} := by
  obtain ⟨short, few, mem_short⟩ : ∃ short : Finset (Fin b → F),
      #short ≤ (b * (Nat.card F - 1) + 1) ^ w ∧ ∀ s, hammingNorm s ≤ w → s ∈ short := by
    have := Fintype.ofFinite F
    refine ⟨univ.filter fun s : Fin b → F => hammingNorm s ≤ w, ?_, by simp⟩
    simpa [Code.card_hammingNorm_le] using Code.ballVolume_le_pow (Fintype.card F) b w
  have near : #(short.image fun s => x - ∑ i, s i • u i) ≤ _ := card_image_le.trans few
  refine (card_le_card fun y hy => ?_).trans ((card_union_le _ _).trans (Nat.add_le_add_right near _))
  obtain ⟨hy, collide⟩ := mem_filter.1 hy
  obtain ⟨s, hs⟩ := (mem_span_range_iff_exists_fun F).1 collide
  rcases le_total (hammingNorm s) w with h | h
  · exact mem_union_left _ (mem_image.2 ⟨s, mem_short s h, by simp [hs]⟩)
  · exact mem_union_right _ (mem_filter.2 ⟨hy, s, h, hs ▸ mem_span_singleton_self _⟩)

/-- **Shortening is a hash function for long lists.** Dividing by `b` rows leaves `q ^ d` buckets. If the list is much
longer than that, then the number of collisions is within a factor `2 ^ g` of the least possible. -/
theorem SmallBias.ex_collisions_le {p : Params F} {ν : Law V} (h : SmallBias F p.β ν) {K b d len : ℕ}
    (dim : finrank F V = K) (large : 100 * p.g ≤ K) (small : K ≤ 2 ^ p.κ) (hb : b + d = K) (hd : 4 * d ≤ K)
    (long : 2 * (p.a * d) + p.g ≤ len) {L : Finset V} (hL : #L ≤ 2 ^ len) :
    (ν.iid (Fin b)).ex (fun u => (Nat.card F : ℝ) ^ d * collisions L (rowSpan F u)) ≤ 2 ^ (2 * len + p.g) := by
  classical
  have sizes := p.sizes
  have one_le_q : (1 : ℝ) ≤ Nat.card F := Nat.one_le_cast.2 Nat.card_pos
  have q_le : (Nat.card F : ℝ) ≤ 2 ^ p.a := by exact_mod_cast p.card_le
  have buckets : (Nat.card F : ℝ) ^ d ≤ 2 ^ (p.a * d) := by rw [pow_mul]; gcongr
  -- A sum is long if it has `w` terms or more.
  obtain ⟨w, le_w, w_le⟩ : ∃ w, p.a * d ≤ p.g / 4 * w ∧ p.g / 4 * w ≤ p.a * d + p.g :=
    ⟨p.a * d / (p.g / 4) + 1, (Nat.lt_mul_div_succ _ (by omega)).le, by
      have := Nat.mul_div_le (p.a * d) (p.g / 4); rw [Nat.mul_succ]; omega⟩
  have short : Nat.card F ^ d * (b * (Nat.card F - 1) + 1) ^ w ≤ 2 ^ len := by
    have : b * (Nat.card F - 1) + 1 ≤ 2 ^ (p.g / 4) :=
      calc b * (Nat.card F - 1) < 2 ^ p.κ * 2 ^ p.a :=
            Nat.mul_lt_mul_of_le_of_lt (by omega) (by have := p.card_le; have := Nat.two_pow_pos p.a; omega) (by omega)
        _ ≤ 2 ^ (p.g / 4) := pow_add 2 p.κ p.a ▸ Nat.pow_le_pow_right two_pos (by omega)
    calc _ ≤ (2 ^ p.a) ^ d * (2 ^ (p.g / 4)) ^ w := by gcongr; exact p.card_le
      _ ≤ 2 ^ len := by rw [← pow_mul, ← pow_mul, ← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
  generalize hq : (Nat.card F : ℝ) = q at *
  have q_pos : 0 < q := by linarith
  have longSum (v : V) : q ^ d * (ν.iid (Fin b)).pr
      (fun u => ∃ s : Fin b → F, w ≤ hammingNorm s ∧ ∑ i, s i • u i ∈ span F {v}) ≤ q + 1 + 1 := by
    have line : finrank F (span F {v}) ≤ 1 := by simpa using finrank_span_le_card (R := F) {v}
    have := h.pr_long_sum_le (ι := Fin b) (w := w) dim large small (by simp; omega) (span F {v}) (by omega)
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans ?_
    rw [mul_add, mul_add, hq, inv_pow, inv_pow, ← div_eq_mul_inv, ← div_eq_mul_inv, ← mul_div_assoc]
    refine add_le_add (add_le_add ?_ ?_) ?_ <;> rw [div_le_iff₀ (by positivity)]
    · rw [← pow_add, ← pow_succ']
      exact pow_le_pow_right₀ one_le_q (by simp; omega)
    · rw [one_mul]
      exact pow_le_pow_right₀ one_le_q (by omega)
    · rw [one_mul]
      exact buckets.trans (pow_le_pow_right₀ one_le_two le_w)
  have hL : (#L : ℝ) ≤ 2 ^ len := by exact_mod_cast hL
  have entry (x : V) :
      q ^ d * (ν.iid (Fin b)).ex (fun u => #{y ∈ L | x - y ∈ rowSpan F u}) ≤ 2 ^ len + 2 ^ len * (q + 1 + 1) := by
    refine (mul_le_mul_of_nonneg_left (Law.ex_mono _ fun u => Nat.cast_le.2 (card_bucket_le u L x w))
      (by positivity)).trans ?_
    simp only [Nat.cast_add, Law.ex_add, Law.ex_const, Law.ex_card_filter]
    rw [mul_add, mul_sum]
    refine add_le_add (by rw [← hq]; exact_mod_cast short) ((sum_le_sum fun y _ => longSum (x - y)).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    gcongr
  have slack : q + 3 ≤ 2 ^ p.g :=
    le_trans (by rw [pow_add]; linarith) (pow_le_pow_right₀ one_le_two (by omega : p.a + 2 ≤ p.g))
  simp only [collisions, Law.ex_const_mul, Law.ex_sum]
  calc _ ≤ ∑ _x ∈ L, (2 ^ len + 2 ^ len * (q + 1 + 1)) := mul_sum .. |>.trans_le (sum_le_sum fun x _ => entry x)
    _ = #L * (2 ^ len * (q + 3)) := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ 2 ^ len * (2 ^ len * 2 ^ p.g) := by gcongr
    _ = 2 ^ (2 * len + p.g) := by ring

end RandomShortening
