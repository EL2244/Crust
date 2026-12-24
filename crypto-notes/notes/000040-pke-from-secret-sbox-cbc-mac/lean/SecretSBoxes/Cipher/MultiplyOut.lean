import SecretSBoxes.Cipher.Middle
import SecretSBoxes.Cipher.TwoSums
import SecretSBoxes.Requirements

/-!
# A function of two sums is a short sum of products (Section 4.1, Lemma 9.4)

A bit of the value is a polynomial in the `2 w` bits of the two sums, and each of those is a sum of lookups. Multiply out.
For each of the `2 w` bits a product takes one of the lookups or none, and within a product the lookups that read the same
word merge into one. With `K` lookups in each sum this leaves `(K + 1) ^ (2 w) = N ^ (2 log (K + 1))` products.
-/

set_option synthInstance.maxSize 4096
noncomputable section
namespace SecretSBoxes.Cipher
open Complexity Finset

/-- Any function of a sum of strings, multiplied out. For each bit `t`, a product chooses one of the strings or none. -/
theorem multiply_out {B : Type} (ι : Type) [Fintype B] [DecidableEq B] [Fintype ι] [DecidableEq ι] (G : (B → F2) → F2) :
    ∃ coefficient : (B → Option ι) → F2, ∀ y : ι → B → F2,
      G (∑ i, y i) = ∑ choice, coefficient choice * ∏ i, ∏ t with choice t = some i, y i t := by
  refine ⟨fun choice => ∑ c, G c * ∏ t with choice t = none, (c t + 1), fun y => ?_⟩
  have indicator (c y : B → F2) : (if c = y then 1 else 0) = ∏ t, (c t + 1 + y t) := by
    simp only [add_right_comm _ (1 : F2), F2.prod_add_add_one]
  have expanded (c : B → F2) : ∏ t, (c t + 1 + (∑ i, y i) t) = ∑ choice : B → Option ι,
      (∏ t with choice t = none, (c t + 1)) * ∏ i, ∏ t with choice t = some i, y i t := calc
    _ = ∏ t, ∑ o : Option ι, o.elim (c t + 1) fun i => y i t := by
      simp only [Finset.sum_apply, Fintype.sum_option, Option.elim]
    _ = ∑ choice : B → Option ι, ∏ t, (choice t).elim (c t + 1) fun i => y i t := by
      rw [prod_univ_sum, Fintype.piFinset_univ]
    _ = ∑ choice : B → Option ι, ∏ o : Option ι, ∏ t with choice t = o, o.elim (c t + 1) fun i => y i t :=
      sum_congr rfl fun choice _ => (prod_fiberwise univ choice _).symm.trans <|
        prod_congr rfl fun o _ => prod_congr rfl fun t chosen => by rw [(mem_filter.1 chosen).2]
    _ = _ := by simp only [Fintype.prod_option, Option.elim]
  calc _ = ∑ c, G c * if c = ∑ i, y i then 1 else 0 := by simp
    _ = _ := by
      simp only [indicator, expanded, mul_sum, sum_mul, mul_assoc]
      exact sum_comm

/-- **Section 4.1.** Solve equation (4.1) for one word of the column, and multiply out one sum after the other. -/
theorem _root_.SecretSBoxes.link_is_a_sum_of_products : LinkIsASumOfProducts := by
  intro K w Λ S d k i b admissible
  have : NeZero K := ⟨k.pos.ne'⟩
  obtain ⟨row, rfl⟩ : ∃ row, d = k + row := ⟨d - k, by simp⟩
  obtain ⟨A, B, link⟩ := middle_sbox_links_two_sums K w Λ S k row admissible
  have solved (x : Block K w) : encrypt Λ S x k i = (B i).symm (S 1 (k + row) row (∑ j, A j (x (k + row + j) j)) -
      ∑ j, if j ≠ i then B j (encrypt Λ S x k j) else 0) := by
    rw [link, ← sum_filter, filter_ne', sum_erase_eq_sub (mem_univ i), sub_sub_cancel, Equiv.symm_apply_apply]
  choose G first using fun z' => multiply_out (Fin K) fun z => (B i).symm (S 1 (k + row) row z - z') b
  choose coefficient second using fun choice => multiply_out (Fin K) (G · choice)
  obtain ⟨choices⟩ : Nonempty (Fin ((K + 1) ^ (2 * w)) ≃ (Fin w → Option (Fin K)) × (Fin w → Option (Fin K))) :=
    Fintype.card_eq.1 (by simp [two_mul, pow_add])
  -- A product vanishes if it chooses the missing word `i`. This factor and the coefficient go into one of the tables.
  let constant (c : (Fin w → Option (Fin K)) × (Fin w → Option (Fin K))) : F2 :=
    coefficient c.1 c.2 * ∏ t with c.2 t = some i, 0
  refine ⟨fun p j v => (if j = i then constant (choices p) else 1) * ∏ t with (choices p).1 t = some j, A j v t,
    fun p j v => ∏ t with (choices p).2 t = some j, B j v t, fun x => ?_⟩
  refine (congrFun (solved x) b).trans ((first _ _).trans ?_)
  simp only [second, sum_mul]
  rw [← Fintype.sum_prod_type', ← choices.sum_comp]
  refine sum_congr rfl fun p _ => ?_
  rw [prod_mul_distrib, prod_ite_eq', ite_eq_left (mem_univ i), ← mul_prod_erase univ _ (mem_univ i), ← filter_ne',
    prod_congr rfl (g := fun j => ∏ t with (choices p).2 t = some j, B j (encrypt Λ S x k j) t) (s₁ := {j | j ≠ i})
      fun j other => by rw [ite_eq_left (mem_filter.1 other).2]]
  simp only [constant, ne_eq, not_true, ite_false, Pi.zero_apply]
  ring

variable {J : Type} [Fintype J] {side : J → Bool} {w : ℕ}

/-- Each piece of a point is one of its words, repeated to the length `t`. -/
def piece (t : ℕ) (a : Fin (Fintype.card (Bool ⊕ J))) (p : Point J w) : Fin t → Word w :=
  fun _ => Sum.elim p.1 p.2 ((Fintype.equivFin _).symm a)

theorem piece_isProj (t : ℕ) (a : Fin (Fintype.card (Bool ⊕ J))) : IsProj (piece (w := w) t a) :=
  .pi fun _ => by unfold piece; fun_prop

/-- **Lemma 9.4.** The same for any function of two sums, in the form that the scheme needs. Here each bit may choose from all
the `n` words, which gives `(n + 1) ^ (2 w)` products. -/
theorem TwoSums.isSumOfProducts (F : TwoSums side w) {t : ℕ} (large : (Fintype.card J + 3) ^ 2 ≤ 2 ^ t) (b : Fin w) :
    IsSumOfProducts (piece t) (N w ^ t) fun p => F.eval p b := by
  classical
  let W : Bool ⊕ J → Word w → Bool → Word w :=
    Sum.elim (fun i v s => if i = s then F.first i v else 0) fun j v s => if side j = s then F.other j v else 0
  let T (choice : Bool × Fin w → Option (Bool ⊕ J)) (i : Bool ⊕ J) (v : Word w) := ∏ t with choice t = some i, W i v t.1 t.2
  obtain ⟨coefficient, expanded⟩ := multiply_out (Bool ⊕ J) fun y : Bool × Fin w → F2 => F.outer (fun s t => y (s, t)) b
  refine ⟨Bool × Fin w → Option (Bool ⊕ J), inferInstance, ?_⟩
  obtain _ | t := t
  · exact absurd large (by rw [not_le, pow_zero]; exact Nat.one_lt_pow two_ne_zero (by omega))
  refine ⟨fun choice a y => coefficient choice * T choice ((Fintype.equivFin _).symm a) (y 0), ?_, fun p => ?_⟩
  · calc _ = ((Fintype.card J + 3) ^ 2) ^ w := by
          rw [Fintype.card_fun, Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
            Fintype.card_fin, pow_mul, add_comm 2]
      _ ≤ (2 ^ (t + 1)) ^ w := Nat.pow_le_pow_left large w
      _ = _ := by rw [← pow_mul, pow_mul']
  · have sums : F.sums p = fun s t => ∑ i, W i (Sum.elim p.1 p.2 i) s t := funext₂ fun s t => by
      rw [← Finset.sum_apply, Fintype.sum_sum_type]
      simp only [W, Sum.elim_inl, Sum.elim_inr, sum_ite_eq', mem_univ, ite_true, TwoSums.sums]
    have idempotent (c : F2) : ∏ _a : Fin (Fintype.card (Bool ⊕ J)), c = c := by
      rcases F2.eq_zero_or_one c with rfl | rfl <;> simp
    specialize expanded fun i t => W i (Sum.elim p.1 p.2 i) t.1 t.2
    simp only [Finset.sum_apply] at expanded
    refine (congrArg (F.outer · b) sums).trans (expanded.trans (sum_congr rfl fun choice _ => ?_))
    rw [prod_mul_distrib, idempotent, ← (Fintype.equivFin (Bool ⊕ J)).symm.prod_comp]
    rfl

end SecretSBoxes.Cipher
