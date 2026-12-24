import BlockCiphers.SumsOfProducts.NumberOnTheForehead.SpansAndSubalgebras

/-! The lemma `dedekind_mertens` relates the spans of the coefficients of two polynomials and of their product.
Consequently, for large `e`, a polynomial of degrees `e` in `α` and `i` in `γ` can be written with degrees `e - ρ *
i` in `α` and `i` in the convolution `link α γ ρ` (`aff_pow_mul_le_link`). -/

open scoped Classical

noncomputable section

namespace Pke.Keys.Forehead

variable {K R ι : Type} [Field K] [CommRing R] [Algebra K R] {p p' : ℕ}

/-- The coefficient vector of a product of two polynomials. -/
def conv (a : Fin (p + 1) → R) (b : Fin (p' + 1) → R) (l : Fin (p + p' + 1)) : R :=
  ∑ i : Fin (p + 1), ∑ j : Fin (p' + 1), if (i : ℕ) + j = l then a i * b j else 0

theorem lin_conv_comm_le (a : Fin (p + 1) → R) (b : Fin (p' + 1) → R) : lin K (conv a b) ≤ lin K (conv b a) := by
  refine lin_le.2 fun l => ?_
  convert mem_lin (K := K) (conv b a) (l.cast (by omega)) using 1
  rw [conv, conv, Finset.sum_comm]
  simp only [add_comm, mul_comm, Fin.val_cast]

/-- The case of a coefficient consisting of just one product. -/
theorem mul_mem_lin_conv (a : Fin (p + 1) → R) (b : Fin (p' + 1) → R) (i : Fin (p + 1)) (j : Fin (p' + 1))
    (h : ∀ (i' : Fin (p + 1)) (j' : Fin (p' + 1)), (i' : ℕ) + j' = i + j → i' = i ∧ j' = j) :
    a i * b j ∈ lin K (conv a b) := by
  convert mem_lin (K := K) (conv a b) ⟨i + j, by omega⟩ using 1
  rw [conv, ← Fintype.sum_prod_type', Fintype.sum_eq_single (i, j), ite_eq_left rfl]
  exact fun x hx => ite_eq_right fun e => hx (Prod.ext (h _ _ e).1 (h _ _ e).2)

theorem lin_mul_lin_le_conv (a : Fin (p + 1) → R) (b : Fin 1 → R) : lin K a * lin K b ≤ lin K (conv a b) :=
  lin_mul_lin_le.2 fun i j => mul_mem_lin_conv a b i j fun _ _ _ => by omega

/-- The effect of dropping the leading coefficient of the second polynomial. -/
theorem lin_conv_init_le (a : Fin (p + 1) → R) (b : Fin (p' + 2) → R) :
    lin K (conv a (Fin.init b)) ≤ lin K (conv a b) ⊔ (K ∙ b (Fin.last _)) * lin K a := by
  refine lin_le.2 fun l => ?_
  have eq : conv a (Fin.init b) l =
      conv a b l.castSucc - ∑ i : Fin (p + 1), if (i : ℕ) + (p' + 1) = l then b (Fin.last _) * a i else 0 := by
    simp only [conv, Fin.sum_univ_castSucc (n := p' + 1), Finset.sum_add_distrib, Fin.init, Fin.val_castSucc,
      Fin.val_last, mul_comm, add_sub_cancel_right]
  rw [eq]
  refine sub_mem (Submodule.mem_sup_left (mem_lin _ _)) (Submodule.mem_sup_right (sum_mem fun i _ => ?_))
  split_ifs
  · exact Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) (mem_lin a i)
  · exact zero_mem _

theorem dedekind_mertens_one (a : Fin (p + 1) → R) (b : Fin (p' + 1) → R) :
    lin K a ^ (p' + 1) * lin K b ≤ lin K a ^ p' * lin K (conv a b) := by
  induction p' generalizing p with
  | zero => simpa using lin_mul_lin_le_conv a b
  | succ p' ihb =>
  induction p with
  | zero =>
    rw [pow_succ _ (p' + 1), mul_assoc, mul_comm (lin K a) (lin K b)]
    exact mul_le_mul_right ((lin_mul_lin_le_conv b a).trans (lin_conv_comm_le b a)) _
  | succ p iha =>
    have hA : lin K (Fin.init a) ⊔ (K ∙ a (Fin.last _)) = lin K a := lin_init_sup a
    have hB : lin K (Fin.init b) ⊔ (K ∙ b (Fin.last _)) = lin K b := lin_init_sup b
    have hb := (ihb a (Fin.init b)).trans (mul_le_mul_right (lin_conv_init_le a b) _)
    have ha := (iha (Fin.init a)).trans (mul_le_mul_right ((lin_conv_comm_le _ b).trans (lin_conv_init_le b a)) _)
    have hC := lin_conv_comm_le (K := K) b a
    have top : (K ∙ a (Fin.last _)) * (K ∙ b (Fin.last _)) ≤ lin K (conv a b) := by
      rw [Submodule.span_mul_span, Set.singleton_mul_singleton, Submodule.span_singleton_le_iff_mem]
      exact mul_mem_lin_conv a b _ _ fun i j h => by simp only [Fin.ext_iff, Fin.val_last] at h ⊢; omega
    generalize lin K (conv a b) = C, lin K (conv b a) = C', lin K a = A, lin K b = B, lin K (Fin.init a) = A',
      lin K (Fin.init b) = B', (K ∙ a (Fin.last _)) = x, (K ∙ b (Fin.last _)) = y at *
    have hx : x ≤ A := hA ▸ le_sup_right
    have hA' : A' ≤ A := hA ▸ le_sup_left
    have hy : x * (A ^ (p' + 1) * y) ≤ A ^ (p' + 1) * C := by
      rw [mul_left_comm]
      gcongr
    have lead : x * A ^ (p' + 1) * B ≤ A ^ (p' + 1) * C := by
      rw [mul_assoc, ← hB, Submodule.mul_sup, Submodule.mul_sup]
      refine sup_le ((mul_le_mul_right hb x).trans ?_) hy
      rw [Submodule.mul_sup, Submodule.mul_sup]
      refine sup_le ?_ (hy.trans_eq' (Eq.symm <| by ring))
      rw [pow_succ', mul_assoc]
      gcongr
    have rest : A' ^ (p' + 1 + 1) * B ≤ A ^ (p' + 1) * C := by
      refine ha.trans ?_
      rw [Submodule.mul_sup]
      refine sup_le (by gcongr) (lead.trans' ?_)
      rw [mul_left_comm, mul_assoc]
      gcongr
    rw [mul_comm, ← congrArg (· ^ (p' + 1 + 1)) hA]
    refine mul_sup_pow_le fun i j hij => ?_
    obtain _ | j := j
    · rwa [pow_zero, mul_one, mul_comm, show i = p' + 1 + 1 from hij]
    · calc B * A' ^ i * x ^ (j + 1) = x * (A' ^ i * x ^ j) * B := by ring
        _ ≤ x * (A ^ i * A ^ j) * B := by gcongr
        _ ≤ A ^ (p' + 1) * C := by rwa [← pow_add, show i + j = p' + 1 by omega]

theorem dedekind_mertens (a : Fin (p + 1) → R) (b : Fin (p' + 1) → R) (i : ℕ) :
    lin K a ^ (p' + i) * lin K b ^ i ≤ lin K a ^ p' * lin K (conv a b) ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    calc lin K a ^ (p' + (i + 1)) * lin K b ^ (i + 1)
        = lin K a ^ i * lin K b ^ i * (lin K a ^ (p' + 1) * lin K b) := by ring
      _ ≤ lin K a ^ i * lin K b ^ i * (lin K a ^ p' * lin K (conv a b)) :=
          mul_le_mul_right (dedekind_mertens_one a b) _
      _ = lin K a ^ (p' + i) * lin K b ^ i * lin K (conv a b) := by ring
      _ ≤ lin K a ^ p' * lin K (conv a b) ^ i * lin K (conv a b) := by gcongr
      _ = lin K a ^ p' * lin K (conv a b) ^ (i + 1) := by ring

theorem conv_mem (a : Fin (p + 1) → R) (b : Fin (p' + 1) → R) (l : Fin (p + p' + 1)) :
    conv a b l ∈ lin K a * lin K b := by
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  split_ifs
  · exact Submodule.mul_mem_mul (mem_lin a i) (mem_lin b j)
  · exact zero_mem _

theorem aff_pow_entries_le (α : ι → R) (ρ : ℕ) : aff K (fun i => α i ^ ρ) ≤ aff K α ^ ρ :=
  aff_le.2 ⟨one_le_pow_of_one_le' (one_le_aff α) ρ, fun i => Submodule.pow_mem_pow _ (mem_aff α i) ρ⟩

/-- A sufficiently long product of entries has the `ρ`-th power of some entry as a factor. -/
theorem aff_pow_le_mul [Fintype ι] (α : ι → R) {ρ e : ℕ} (he : ρ * Fintype.card ι ≤ e) :
    aff K α ^ (e + ρ) ≤ aff K α ^ e * aff K fun i => α i ^ ρ := by
  classical
  rw [← one_mul (aff K α ^ (e + ρ)), ← one_mul (aff K α ^ e), mul_assoc]
  refine mul_aff_pow_le fun u hu l hl => Submodule.mul_mem_mul hu ?_
  by_cases h : ∃ i, ρ ≤ l.count i
  · obtain ⟨i, hi⟩ := h
    obtain ⟨l, rfl⟩ := Multiset.le_iff_exists_add.1 (Multiset.le_count_iff_replicate_le.1 hi)
    rw [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate, Multiset.prod_replicate]
    exact Submodule.mul_mem_mul_rev (prod_mem_aff_pow (v := α) (by simp at hl; omega)) (mem_aff (fun i => α i ^ ρ) i)
  · have hl : l.card ≤ e := by
      rw [← Multiset.sum_count_eq_card fun i _ => Finset.mem_univ i]
      refine (Finset.sum_le_card_nsmul _ _ ρ fun i _ => (not_le.1 fun hi => h ⟨i, hi⟩).le).trans ?_
      rwa [smul_eq_mul, mul_comm]
    rw [← mul_one (l.map α).prod]
    exact Submodule.mul_mem_mul (prod_mem_aff_pow (v := α) hl) (Submodule.one_le.1 (one_le_aff _))

theorem aff_pow_le_mul_pow [Fintype ι] (α : ι → R) {ρ e : ℕ} (he : ρ * Fintype.card ι ≤ e) (n : ℕ) :
    aff K α ^ (e + ρ * n) ≤ aff K α ^ e * aff K (fun i => α i ^ ρ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mul_add_one, ← add_assoc]
    calc aff K α ^ (e + ρ * n + ρ) ≤ aff K α ^ (e + ρ * n) * aff K fun i => α i ^ ρ := aff_pow_le_mul α (by omega)
      _ ≤ aff K α ^ e * aff K (fun i => α i ^ ρ) ^ n * aff K fun i => α i ^ ρ := by gcongr
      _ = _ := by ring

/-- The convolution `(1, α ^ ρ) ⋆ (1, γ)`. -/
def link (α : Fin p → R) (γ : Fin p' → R) (ρ : ℕ) : Fin (p + p' + 1) → R :=
  conv (Fin.cons 1 fun i => α i ^ ρ) (Fin.cons 1 γ)

theorem link_mem (α : Fin p → R) (γ : Fin p' → R) (ρ : ℕ) (l : Fin (p + p' + 1)) :
    link α γ ρ l ∈ aff K α ^ ρ * aff K γ := by
  have h := conv_mem (K := K) (Fin.cons 1 fun i => α i ^ ρ) (Fin.cons 1 γ) l
  rw [lin_cons_one, lin_cons_one] at h
  exact mul_le_mul_left (aff_pow_entries_le α ρ) _ h

theorem aff_pow_mul_le_link (α : Fin p → R) (γ : Fin p' → R) {ρ e i : ℕ} (hρ : 1 ≤ ρ)
    (he : ρ * (i + (p + p' + 1)) ≤ e) :
    aff K α ^ e * aff K γ ^ i ≤ aff K α ^ (e - ρ * i) * lin K (link α γ ρ) ^ i := by
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + ρ * (p' + i) := Nat.exists_eq_add_of_le' (by nlinarith)
  have dm := dedekind_mertens (K := K) (Fin.cons 1 fun i => α i ^ ρ) (Fin.cons 1 γ) i
  rw [lin_cons_one, lin_cons_one] at dm
  calc aff K α ^ (e' + ρ * (p' + i)) * aff K γ ^ i
      ≤ aff K α ^ e' * aff K (fun i => α i ^ ρ) ^ (p' + i) * aff K γ ^ i := by
        gcongr
        exact aff_pow_le_mul_pow α (by rw [Fintype.card_fin]; nlinarith) _
    _ ≤ aff K α ^ e' * ((aff K α ^ ρ) ^ p' * lin K (link α γ ρ) ^ i) := by
        rw [mul_assoc, link]
        refine mul_le_mul_right (dm.trans ?_) _
        gcongr
        exact aff_pow_entries_le α ρ
    _ = _ := by rw [mul_add, ← add_assoc, Nat.add_sub_cancel]; ring

end Pke.Keys.Forehead
