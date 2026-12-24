import FeistelBeyondBirthday.Degree
import FeistelBeyondBirthday.Degree.Independence

/-! # Rare keys make collisions in bulk (Section 3.2)

If every table is zero on a set `W` of two or more words, then the plaintexts of the grid `W × W` never leave it, and all of them
collide in every round. So there are bad keys, however many rounds there are. They are rare, but on a large grid they make the sum of
the biases huge. This is why the proofs discard them before taking the sum. -/

noncomputable section
namespace FeistelBeyondBirthday
open Equiv Finset Function

variable {G : Type} [AddCommGroup G] {r : ℕ} {W : Finset G} {key : Fin r → G → G}

/-- Every table is zero on `W`. -/
def VanishesOn (W : Finset G) (key : Fin r → G → G) : Prop := ∀ h, ∀ w ∈ W, key h w = 0

/-- On the grid, the rounds only swap the words. -/
theorem VanishesOn.stays_in_grid (zero : VanishesOn W key) {x : G × G} (hx : x ∈ W ×ˢ W) (h : ℕ) :
    firstRounds feistelRound key h x ∈ W ×ˢ W ∧
      firstRounds feistelRound key h x = firstRounds feistelRound (0 : Fin r → G → G) h x := by
  induction h with
  | zero => exact ⟨hx, rfl⟩
  | succ h ih =>
    obtain ⟨left, right⟩ := mem_product.1 ih.1
    rw [firstRounds, firstRounds, Perm.mul_apply, Perm.mul_apply, ← ih.2]
    generalize firstRounds feistelRound key h x = y at *
    split_ifs <;> simp [feistelRound, zero _ _ right, left, right]

/-- **Such a key is bad.** In every round the grid is permuted, and each of its rows reads a single entry. -/
theorem VanishesOn.not_isGoodKey (zero : VanishesOn W key) (two : 1 < #W) {D : ℝ} (hD : #W ^ 2 ≤ D) : ¬IsGoodKey D key := by
  intro good
  have some := card_pos.1 two.pos
  obtain ⟨x, hx, h, -, alone⟩ := good (W ×ˢ W) (some.product some) (by simpa [sq] using hD)
  let π := firstRounds feistelRound key h
  have onto : (W ×ˢ W).map π.toEmbedding = W ×ˢ W := map_eq_of_subset (forall_mem_map.2 fun x hx => (zero.stays_in_grid hx h).1)
  obtain ⟨w, hw, other⟩ := exists_mem_ne two (π x).1
  obtain ⟨x', hx', e⟩ := mem_map.1 (onto.ge (mk_mem_product hw (mem_product.1 (zero.stays_in_grid hx h).1).2))
  exact alone x' hx' (by rintro rfl; exact other (congrArg Prod.fst e).symm) (congrArg Prod.snd e :)

/-- It takes only `#W` lucky entries in each table to make `#W ^ 2` plaintexts collide. -/
theorem pr_vanishesOn [Fintype G] (r : ℕ) (W : Finset G) :
    (unif (Fin r → G → G)).pr (VanishesOn W) = 1 / Fintype.card G ^ (#W * r) := by
  have table := pr_fun_forall_eq (x := fun w : W => (w : G)) Subtype.val_injective fun _ => (0 : G)
  simp only [Subtype.forall, Fintype.card_coe] at table
  refine (pr_unif_forall fun f : G → G => ∀ w ∈ W, f w = 0).trans ?_
  rw [table, Fintype.card_fin, one_div_pow, pow_mul]

/-- **With the bad keys, the sum of the biases is huge.** The exponent `#W ^ 2` soon outgrows `#W * r`. -/
theorem grid_makes_sum_large [Fintype G] [DecidableEq G] {D : ℕ} {S : ℝ}
    (sum : BiasSumAtMost ((unif (Fin r → G → G)).map (network feistelRound)) D S) (W : Finset G) (hD : #W ^ 2 ≤ D)
    (half : 2 * #W ^ 2 ≤ Fintype.card G ^ 2) :
    (Fintype.card G ^ 2 / 2 : ℝ) ^ #W ^ 2 / (Fintype.card G ^ 2) ^ (#W * r) ≤ 2 * (1 + S) := by
  let swaps (π : Perm (G × G)) : Prop := ∀ x ∈ W ×ˢ W, π x = network feistelRound (0 : Fin r → G → G) x
  have size : #(W ×ˢ W) = #W ^ 2 := by rw [card_product, sq]
  have blocks : Fintype.card (G × G) = Fintype.card G ^ 2 := by rw [Fintype.card_prod, sq]
  have real : 1 / Fintype.card G ^ (#W * r) ≤ ((unif (Fin r → G → G)).map (network feistelRound)).pr swaps :=
    (pr_vanishesOn r W).ge.trans (Law.pr_mono (unif (Fin r → G → G)) (E' := fun key => swaps (network feistelRound key))
      fun key zero x hx => (zero.stays_in_grid hx r).2)
  have ideal : (unif _).pr swaps ≤ (2 / Fintype.card G ^ 2) ^ #W ^ 2 := by
    simpa only [size, blocks, Nat.cast_pow] using
      (wiseIndependent_unif D).pr_agree_le (network feistelRound (0 : Fin r → G → G)) (size.trans_le hD) (by rwa [size, blocks])
  have fooled := sum.fools.pr_agree_sq_le (network feistelRound (0 : Fin r → G → G)) (size.trans_le hD)
  have := sum.fools.nonneg
  have B_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  generalize (Fintype.card G : ℝ) = B at *
  have bound := ((pow_le_pow_left₀ (by positivity) real 2).trans fooled).trans (mul_le_mul_of_nonneg_left ideal (by positivity))
  rwa [← div_le_iff₀ (by positivity), one_div_pow, pow_right_comm, div_right_comm, ← one_div_pow, one_div_div] at bound

end FeistelBeyondBirthday
