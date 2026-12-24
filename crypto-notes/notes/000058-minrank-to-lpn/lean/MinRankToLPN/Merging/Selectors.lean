import MinRankToLPN.Merging.Sampling
import MinRankToLPN.Merging.Encrypting

/-!
# Selector bits (Lemma 11.2)

The test that the selector bits have a given value is a product of tests on single bits. Each of the `r` products of a pad deals these
out to its `g` factors in its own way. Then every cross term between different products misses some selector bits.
-/

noncomputable section
namespace MinRankToLPN.Merging
open Finset

/-- For each of `r` products, a way to split the test for equality on `Sel` into `g` tests. Tests that are not all from one product
together see only a value in `Small`. -/
structure Selector (g r : ℕ) (Sel Small : Type) where
  test : Fin r → Fin g → Sel → Sel → Prop
  test_all : ∀ i v x, (∀ u, test i u v x) ↔ v = x
  seen : (Fin g → Fin r) → Sel → Small
  test_seen : ∀ w, ¬Constant w → ∀ x x', seen w x = seen w x' → ∀ u v, test (w u) u v x ↔ test (w u) u v x'

variable {g r : ℕ} [NeZero g]

/-- Let each product give one bit to a random factor. A cross term misses the bit with a constant probability. (The paper's bound is
better, but any constant will do.) -/
theorem le_pr_unread {w : Fin g → Fin r} (mixed : ¬Constant w) :
    (1 / g : ℝ) ^ g ≤ ((unif (Fin g)).iid (Fin r)).pr fun c => ∀ u, c (w u) ≠ u := by
  choose other ne using fun i => not_forall.1 (not_exists.1 mixed i)
  have pos : (1 : ℝ) ≤ g := Nat.one_le_cast.2 (NeZero.pos g)
  calc (1 / g : ℝ) ^ g ≤ (1 / g) ^ #(univ.image w) :=
        pow_le_pow_of_le_one (by positivity) ((div_le_one (by linarith)).2 pos) (card_image_le.trans (by simp))
    _ = ((unif (Fin g)).iid (Fin r)).pr fun c => ∀ i ∈ univ.image w, c i = other i := by
        rw [Law.iid, Law.pr_pi_forall_mem _ _ fun i c => c = other i, ← prod_const]
        exact prod_congr rfl fun i _ => by rw [← Law.mass_def, mass_unif, Fintype.card_fin]
    _ ≤ _ := Law.pr_mono _ fun c h u eq => ne (w u) (by rw [← h _ (mem_image_of_mem w (mem_univ u)), eq])

/-- **Lemma 11.2,** with a worse constant. With enough selector bits, every cross term misses `k` of them. -/
theorem exists_selector {k : ℕ} (few : r ^ g ≤ 2 ^ k) :
    Nonempty (Selector g r (Fin (4 * g ^ g * k + k) → Bool) (Fin (2 ^ (4 * g ^ g * k)))) := by
  classical
  obtain ⟨deal, many⟩ := exists_sample_many (fun _ : Fin (4 * g ^ g * k + k) => (unif (Fin g)).iid (Fin r))
    (fun (w : Fin g → Fin r) _ c => ∀ u, c (w u) ≠ u) (L := k) (by simpa using few)
  have unread (w) (mixed : ¬Constant w) : k ≤ #{b | ∀ u, deal b (w u) ≠ u} := by
    have mean := (sum_le_sum fun _ _ => le_pr_unread mixed).trans (many w)
    have one : (g : ℝ) ^ g * (1 / g) ^ g = 1 := by rw [← mul_pow, mul_one_div_cancel (Nat.cast_ne_zero.2 (NeZero.ne g)), one_pow]
    have : 0 ≤ k * (1 / g : ℝ) ^ g := by positivity
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at mean
    push_cast at mean
    exact (Nat.cast_le (α := ℝ)).1 (by nlinarith)
  have compress (w : Fin g → Fin r) : ∃ seen : (Fin (4 * g ^ g * k + k) → Bool) → Fin (2 ^ (4 * g ^ g * k)),
      ¬Constant w → ∀ x x', seen x = seen x' → ∀ b u, deal b (w u) = u → x b = x' b := by
    by_cases mixed : Constant w
    · exact ⟨fun _ => ⟨0, Nat.two_pow_pos _⟩, fun h => (h mixed).elim⟩
    obtain ⟨e⟩ : Nonempty ((↥(univ.filter fun b => ∀ u, deal b (w u) ≠ u)ᶜ → Bool) ↪ Fin (2 ^ (4 * g ^ g * k))) := by
      refine Function.Embedding.nonempty_of_card_le ?_
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, card_compl, Fintype.card_fin, Fintype.card_fin]
      exact Nat.pow_le_pow_right two_pos (by have := unread w mixed; omega)
    exact ⟨fun x => e fun b => x b, fun _ x x' h b u eq =>
      congrFun (e.injective h) ⟨b, mem_compl.2 fun m => (mem_filter.1 m).2 u eq⟩⟩
  choose seen spec using compress
  exact ⟨{
    test i u v x := ∀ b, deal b i = u → v b = x b
    test_all i v x := ⟨fun h => funext fun b => h _ b rfl, fun h _ b _ => congrFun h b⟩
    seen := seen
    test_seen w mixed x x' h u v := forall_congr' fun b => imp_congr_right fun eq => by rw [spec w mixed x x' h b u eq] }⟩

end MinRankToLPN.Merging
