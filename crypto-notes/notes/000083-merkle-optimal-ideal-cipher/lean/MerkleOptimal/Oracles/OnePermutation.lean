import Shared.Probability.Birthday

/-!
# The entries of one random permutation

This is the computation in the proof of Lemma 8.3. If `n` entries of a permutation are still unknown, then `a` given new
entries have probability `1 / (n)_a`, where `(n)_a = n (n - 1) ⋯ (n - a + 1)`. So two sets of `a` and `b` entries are
correlated by the factor `(n)_a (n)_b / (n)_{a + b}`, which lies between 1 and `1 / (1 - a b / n)`.
-/

noncomputable section
namespace MerkleOptimal
open Finset

/-! ## Falling factorials -/

theorem cast_descFactorial_pos {n k : ℕ} (le : k ≤ n) : (0 : ℝ) < n.descFactorial k :=
  Nat.cast_pos.2 (Nat.descFactorial_pos.2 le)

theorem descFactorial_add (n a b : ℕ) : n.descFactorial (a + b) = n.descFactorial a * (n - a).descFactorial b := by
  rw [← Nat.descFactorial_mul_descFactorial (a.le_add_right b), Nat.add_sub_cancel_left, mul_comm]

theorem descFactorial_add_le (n a b : ℕ) : n.descFactorial (a + b) ≤ n.descFactorial a * n.descFactorial b :=
  (descFactorial_add n a b).trans_le (Nat.mul_le_mul_left _ (Nat.descFactorial_le b (n.sub_le a)))

theorem descFactorial_le_sub (n a b : ℕ) :
    (n + 1).descFactorial (b + 1) ≤ (n + 1 - a).descFactorial (b + 1) + a * ((b + 1) * n.descFactorial b) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have one : (n + 1 - a).descFactorial (b + 1) ≤ (n - a).descFactorial (b + 1) + (b + 1) * n.descFactorial b :=
      calc _ ≤ (n - a + 1).descFactorial (b + 1) := Nat.descFactorial_le _ (by omega)
        _ ≤ (n - a - b + (b + 1)) * (n - a).descFactorial b :=
          (Nat.succ_descFactorial_succ _ _).trans_le (Nat.mul_le_mul_right _ (by omega))
        _ ≤ _ := (add_mul _ _ _).trans_le
          (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.descFactorial_le b (n.sub_le a))) _)
    rw [Nat.add_sub_add_right, add_one_mul a]
    omega

/-- The union bound: `b` different random points out of `n` hit `a` given ones with probability at most `a b / n`. -/
theorem le_descFactorial_add {n : ℕ} (pos : 0 < n) (a b : ℕ) :
    (1 - a * b / n : ℝ) * (n.descFactorial a * n.descFactorial b) ≤ n.descFactorial (a + b) := by
  rw [descFactorial_add, Nat.cast_mul, mul_left_comm]
  gcongr
  match n, b with
  | n, 0 => simp
  | n + 1, b + 1 =>
    have bound := (Nat.cast_le (α := ℝ)).2 (descFactorial_le_sub n a b)
    rw [Nat.succ_descFactorial_succ] at bound ⊢
    rw [sub_mul, Nat.cast_mul, ← mul_assoc (_ / _), div_mul_cancel₀ _ (by positivity)]
    simp only [Nat.cast_add, Nat.cast_mul] at bound ⊢
    linarith

/-! ## Sets of entries -/

open scoped Classical
variable {B : Type} {P F G : Finset (B × B)}

/-- The pairs `(x, y)` in `F` fit into one permutation. -/
def PartialInjection (F : Finset (B × B)) : Prop := ∀ f ∈ F, ∀ g ∈ F, f.1 = g.1 ↔ f.2 = g.2

theorem PartialInjection.mono (h : PartialInjection G) (sub : F ⊆ G) : PartialInjection F :=
  fun f hf g hg => h f (sub hf) g (sub hg)

theorem PartialInjection.injOn_snd (h : PartialInjection F) : Set.InjOn Prod.snd (F : Set (B × B)) :=
  fun f hf g hg same => Prod.ext ((h f hf g hg).2 same) same

variable [Fintype B]

theorem PartialInjection.card_le (h : PartialInjection F) : #F ≤ Fintype.card B :=
  (card_image_of_injOn h.injOn_snd).ge.trans (card_le_univ _)

/-- The probability that a uniform permutation has the entries `F`. -/
def prPerm (F : Finset (B × B)) : ℝ := (unif (Equiv.Perm B)).pr fun π => ∀ f ∈ F, π f.1 = f.2

/-- The same, given that it has the entries `P`. -/
def prPermGiven (P F : Finset (B × B)) : ℝ := prPerm (P ∪ F) / prPerm P

theorem prPermGiven_nonneg (P F : Finset (B × B)) : 0 ≤ prPermGiven P F :=
  div_nonneg (Law.pr_nonneg _ _) (Law.pr_nonneg _ _)

positivity_lemma prPermGiven_nonneg

theorem prPerm_eq (h : PartialInjection F) : prPerm F = 1 / (Fintype.card B).descFactorial #F :=
  pr_perm_forall_mem_eq F (fun f hf g hg same => Prod.ext same ((h f hf g hg).1 same)) h.injOn_snd

theorem prPerm_eq_zero (h : ¬PartialInjection F) : prPerm F = 0 :=
  Law.pr_eq_zero _ fun π has => h fun f hf g hg => by rw [← has f hf, ← has g hg, π.injective.eq_iff]

theorem prPermGiven_eq_zero (h : ¬PartialInjection (P ∪ F)) : prPermGiven P F = 0 := by
  rw [prPermGiven, prPerm_eq_zero h, zero_div]

theorem prPermGiven_eq (h : PartialInjection (P ∪ F)) :
    prPermGiven P F = 1 / (Fintype.card B - #P).descFactorial #(F \ P) := by
  have hP := h.mono subset_union_left
  have pos := cast_descFactorial_pos hP.card_le
  rw [prPermGiven, prPerm_eq h, prPerm_eq hP, union_comm, ← card_sdiff_add_card, add_comm, descFactorial_add,
    Nat.cast_mul, ← one_div_mul_one_div, mul_div_cancel_left₀ _ (by positivity)]

/-- If `F` and `G` fit into one permutation with `P`, all three probabilities are given by falling factorials. -/
theorem prPermGiven_three (h : PartialInjection (P ∪ (F ∪ G))) (different : Disjoint F G) :
    let n := Fintype.card B - #P;
    #(F \ P) + #(G \ P) ≤ n ∧ prPermGiven P (F ∪ G) = 1 / n.descFactorial (#(F \ P) + #(G \ P)) ∧
      prPermGiven P F * prPermGiven P G = 1 / (n.descFactorial #(F \ P) * n.descFactorial #(G \ P)) := by
  have card : #((F ∪ G) \ P) = #(F \ P) + #(G \ P) := by
    rw [union_sdiff_distrib, card_union_of_disjoint (different.mono sdiff_subset sdiff_subset)]
  refine ⟨?_, card ▸ prPermGiven_eq h, ?_⟩
  · rw [← card]
    exact Nat.le_sub_of_add_le ((card_sdiff_add_card _ _).trans_le (union_comm P _ ▸ h.card_le))
  · rw [prPermGiven_eq (h.mono (union_subset_union_right subset_union_left)),
      prPermGiven_eq (h.mono (union_subset_union_right subset_union_right)), one_div_mul_one_div]

/-- Two sets of entries with no common plaintext and no common ciphertext are at least as likely as they would be under
independence. -/
theorem le_prPermGiven_union (P : Finset (B × B)) (apart : ∀ f ∈ F, ∀ g ∈ G, f.1 ≠ g.1 ∧ f.2 ≠ g.2) :
    prPermGiven P F * prPermGiven P G ≤ prPermGiven P (F ∪ G) := by
  by_cases each : PartialInjection (P ∪ F) ∧ PartialInjection (P ∪ G)
  · have both : PartialInjection (P ∪ (F ∪ G)) := fun f hf g hg => by
      have := each.1 f; have := each.2 f; have := apart f; have := apart g
      grind
    obtain ⟨room, union, product⟩ := prPermGiven_three both (disjoint_left.2 fun f hF hG => (apart f hF f hG).1 rfl)
    rw [union, product]
    exact one_div_le_one_div_of_le (cast_descFactorial_pos room) (mod_cast descFactorial_add_le _ _ _)
  · obtain h | h := not_and_or.1 each <;> simpa [prPermGiven_eq_zero h] using prPermGiven_nonneg P (F ∪ G)

/-- If less than half of a table of size `N` is known, then disjoint sets of `a` and `b` entries are at most
`1 / (1 - 2 a b / N)` times as likely as under independence. -/
theorem prPermGiven_union_le (different : Disjoint F G) (half : F.Nonempty → 2 * #P < Fintype.card B) :
    (1 - #F * #G * (2 / Fintype.card B : ℝ)) * prPermGiven P (F ∪ G) ≤ prPermGiven P F * prPermGiven P G := by
  obtain impossible | both := em' (PartialInjection (P ∪ (F ∪ G)))
  · simpa [prPermGiven_eq_zero impossible] using mul_nonneg (prPermGiven_nonneg P F) (prPermGiven_nonneg P G)
  obtain ⟨room, union, product⟩ := prPermGiven_three both different
  rw [union, product]
  obtain rfl | nonempty := F.eq_empty_or_nonempty
  · simp
  have half := half nonempty
  generalize unknown : Fintype.card B - #P = n at room ⊢
  have size : (n : ℝ)⁻¹ ≤ 2 / Fintype.card B := by
    rw [← one_div, div_le_div_iff₀ (Nat.cast_pos.2 (by omega)) (Nat.cast_pos.2 (by omega))]
    exact_mod_cast (by omega : 1 * Fintype.card B ≤ 2 * n)
  have positive := mul_pos (cast_descFactorial_pos (Nat.le_of_add_right_le room))
    (cast_descFactorial_pos (Nat.le_of_add_left_le room))
  rw [mul_one_div, div_le_div_iff₀ (cast_descFactorial_pos room) positive, one_mul]
  grw [← le_descFactorial_add (by omega), div_eq_mul_inv _ (n : ℝ), size]
  gcongr (1 - #?_ * #?_ * _) * _ <;> exact sdiff_subset

end MerkleOptimal
