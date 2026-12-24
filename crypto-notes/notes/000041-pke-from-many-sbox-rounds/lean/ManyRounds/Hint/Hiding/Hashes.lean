import Foundations.Prob.Hash
import Foundations.Prob.Independent

/-! # Hashes of unpredictable values are uniform

Three general facts. A uniform element is uniform in its class, for any equivalence relation. Values that can each be
exchanged with many others are unlikely to be guessed together. And random functions turn such values into bits that are
jointly close to uniform. -/

noncomputable section
namespace ManyRounds.Hiding
open Pke Finset Function Classical

/-- To draw a uniform element, draw one and then draw again from its class. -/
theorem ex_class {W : Type} [Finite W] [Nonempty W] {r : W → W → Prop} (equiv : Equivalence r)
    [∀ w, Nonempty {w' // r w w'}] (φ : W → ℝ) :
    (unif W).ex (fun w => (unif {w' // r w w'}).ex fun w' => φ w'.1) = (unif W).ex φ := by
  have := Fintype.ofFinite W
  have inner (w : W) : (unif {w' // r w w'}).ex (fun w' => φ w'.1) =
      ∑ w', (if r w' w then 1 else 0) * (φ w' / #(univ.filter (r w'))) := by
    rw [ex_unif, Fintype.expect_eq_sum_div_card, Fintype.card_subtype,
      ← sum_subtype (univ.filter (r w)) (by simp) φ, sum_div, sum_filter]
    refine sum_congr rfl fun w' _ => ?_
    by_cases h : r w w'
    · rw [ite_eq_left h, ite_eq_left (equiv.symm h), one_mul,
        filter_congr (q := r w') fun x _ => ⟨equiv.trans (equiv.symm h), equiv.trans h⟩]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (equiv.symm h'), zero_mul]
  simp only [inner]
  rw [ex_unif, ex_unif, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, sum_comm]
  congr 1
  refine sum_congr rfl fun w' _ => ?_
  have : (#(univ.filter (r w')) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.ne_of_gt (card_pos.2 ⟨w', mem_filter.2 ⟨mem_univ _, equiv.refl w'⟩⟩))
  rw [← sum_mul, sum_boole, mul_div_cancel₀ _ this]

variable {W M X : Type} [Finite W] [Nonempty W]

/-- Suppose that each value has n distinct decoys, and that a symmetry of the sample space moves it to any of them and
leaves the other values alone. Then k values are guessed with probability at most 1/n^k. -/
theorem pr_guess_le {A : Type} (value : W → M → X) (decoy : W → M → A → X) (decoys : M → Finset A) {n : ℝ} (pos : 0 < n)
    (many : ∀ m, n ≤ #(decoys m)) (distinct : ∀ w m, Injective (decoy w m))
    (exchange : ∀ m, ∀ a ∈ decoys m, ∃ φ : W → W, Injective φ ∧
      ∀ w, decoy (φ w) m a = value w m ∧ ∀ m' ≠ m, value (φ w) m' = value w m')
    (x : M → X) (T : Finset M) : (unif W).pr (fun w => ∀ m ∈ T, x m = value w m) ≤ (1 / n) ^ #T := by
  induction T using Finset.induction_on with
  | empty => exact (Law.pr_le_one _ _).trans (by simp)
  | insert m T new ih =>
    rw [card_insert_of_notMem new, pow_succ, mul_one_div, le_div_iff₀ pos, mul_comm]
    refine (mul_le_mul_of_nonneg_right (many m) (Law.pr_nonneg _ _)).trans (le_trans ?_ ih)
    rw [← nsmul_eq_mul]
    refine (card_nsmul_le_sum _ (fun a => (unif W).pr fun w => (∀ m ∈ T, x m = value w m) ∧ x m = decoy w m a) _
      fun a ha => ?_).trans ?_
    · obtain ⟨φ, inj, moves⟩ := exchange m a ha
      conv => rhs; rw [← law_bijective (Finite.injective_iff_bijective.1 inj), pr_law]
      refine Law.pr_mono _ fun w all => ⟨fun m' hm' => ?_, (all m (mem_insert_self _ _)).trans (moves w).1.symm⟩
      rw [(moves w).2 m' fun same => new (same ▸ hm')]
      exact all m' (mem_insert_of_mem hm')
    · simp only [Law.pr_eq]
      rw [← Law.ex_sum]
      refine Law.ex_mono _ fun w => ?_
      split
      · rw [sum_boole, ← Nat.cast_one, Nat.cast_le]
        exact card_le_one.2 fun a ha b hb => distinct w m ((mem_filter.1 ha).2.2.symm.trans (mem_filter.1 hb).2.2)
      · next none => exact (sum_eq_zero fun a _ => ite_eq_right fun h => none h.1).le

variable [Fintype M] [Finite X]

theorem pr_same_hash (x x' : X) : (unif (X → F2)).pr (fun H => H x = H x') = (1 + if x = x' then 1 else 0) / 2 := by
  by_cases same : x = x'
  · simp only [Law.pr, same, ite_true, Law.ex_const]
    norm_num
  · rw [← law_update (K := fun _ : X => F2) x, pr_law, pr_unif_prod]
    simp only [update_self, update_of_ne (Ne.symm same), pr_unif_eq, Law.ex_const, ite_eq_right same]
    simp

/-- The leftover hash lemma, with an independent random function for each value. -/
theorem hashes_are_uniform {Z : Type} [Finite Z] [Nonempty Z] {hash : Z → M → X → F2} (uniform : law hash = unif _)
    (value : W → M → X) {η δ : ℝ} (nonneg : 0 ≤ δ) (small : (1 + η) ^ Fintype.card M ≤ 1 + 4 * δ ^ 2)
    (rare : ∀ w (T : Finset M), (unif W).pr (fun w' => ∀ m ∈ T, value w m = value w' m) ≤ η ^ #T) :
    Close δ (law fun p : Z × W => (p.1, fun m => hash p.1 m (value p.2 m))) (unif (Z × (M → F2))) := by
  refine leftover_hash (fun z w m => hash z m (value w m)) nonneg ?_
  have collide (x x' : M → X) : (unif Z).pr (fun z => (fun m => hash z m (x m)) = fun m => hash z m (x' m)) =
      (2 ^ Fintype.card M)⁻¹ * ∑ T ∈ (univ : Finset M).powerset, ∏ m ∈ T, if x m = x' m then (1 : ℝ) else 0 := by
    rw [← pr_law hash fun H => (fun m => H m (x m)) = fun m => H m (x' m), uniform, ← prod_one_add]
    have := pr_unif_forall_mem (Ω := fun _ : M => X → F2) (fun m H => H (x m) = H (x' m)) univ
    simp only [mem_univ, forall_const, pr_same_hash, prod_div_distrib, prod_const, card_univ] at this
    simp only [funext_iff]
    rw [this, div_eq_inv_mul]
  rw [← law_bijective (Equiv.prodComm (W × W) Z).bijective, pr_law, pr_unif_prod, ex_unif_pair]
  refine Law.ex_le_const _ fun w => (Law.ex_mono _ fun w' => (collide (value w) (value w')).le).trans ?_
  rw [Law.ex_const_mul, Law.ex_sum, div_eq_inv_mul, show (Fintype.card (M → F2) : ℝ) = 2 ^ Fintype.card M by simp]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ small) (by positivity)
  rw [← card_univ, ← prod_const, prod_one_add]
  refine sum_le_sum fun T _ => ?_
  simp only [prod_boole, prod_const]
  refine le_of_eq_of_le ?_ (rare w T)
  rw [Law.pr_eq]
  congr!

end ManyRounds.Hiding
