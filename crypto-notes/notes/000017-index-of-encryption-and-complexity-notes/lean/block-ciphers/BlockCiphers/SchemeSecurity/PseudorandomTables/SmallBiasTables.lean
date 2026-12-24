import BlockCiphers.SchemeSecurity.PseudorandomTables.AvoidingCircuits
import BlockCiphers.SchemeSecurity.PseudorandomTables.ShiftWithSmallOverlap

/-! The table `shift` is a random function of a point's weight, where the n coordinates have random weights up to
2n. Every nontrivial character averages at most one half on these tables (`bias_shift`). For any two or more
disjoint windows, each is a sum of O(n²) products of blind tables (`formsN_shift`). -/

noncomputable section
namespace Pke.Natural
open Finset Classical Pke.Keys Pke.BiasedNoise.Node

variable {n M : ℕ}

def wt (a : Fin n → Fin M) (x : Fin n → F2) : ℕ := ∑ i, if x i = 1 then (a i : ℕ) else 0
def push (W : (Fin n → F2) → F2) (a : Fin n → Fin M) (c : ℕ) : F2 := ∑ x, if wt a x = c then W x else 0

theorem wt_cons (a₀ : Fin M) (a : Fin n → Fin M) (b : F2) (x : Fin n → F2) :
    wt (Fin.cons a₀ a : Fin (n + 1) → Fin M) (Fin.cons b x) = (if b = 1 then (a₀ : ℕ) else 0) + wt a x := by
  unfold wt
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem sum_cons {α β : Type} [Fintype α] [AddCommMonoid β] (f : (Fin (n + 1) → α) → β) :
    ∑ z, f z = ∑ b, ∑ x : Fin n → α, f (Fin.cons b x) := by
  rw [← Fintype.sum_prod_type' (fun b (x : Fin n → α) => f (Fin.cons b x))]
  exact (Finset.sum_equiv (Fin.consEquiv fun _ => α) (fun _ => by simp) fun _ _ => rfl).symm

theorem sum_F2 {β : Type} [AddCommMonoid β] (f : F2 → β) : ∑ b, f b = f 0 + f 1 := Fin.sum_univ_two f

theorem push_cons (W : (Fin (n + 1) → F2) → F2) (a₀ : Fin M) (a : Fin n → Fin M) (c : ℕ) :
    push W (Fin.cons a₀ a) c = push (fun x => W (Fin.cons 0 x)) a c +
      if (a₀ : ℕ) ≤ c then push (fun x => W (Fin.cons 1 x)) a (c - a₀) else 0 := by
  unfold push
  rw [sum_cons, sum_F2]
  simp only [wt_cons, zero_ne_one, ite_false, ite_true, zero_add]
  congr 1
  split_ifs with h
  · refine sum_congr rfl fun x _ => if_congr ?_ rfl rfl
    omega
  · refine sum_eq_zero fun x _ => ite_eq_right ?_
    omega

theorem one_shift (P Q : ℕ → F2) (h : ¬(∀ c, P c = 0) ∨ ¬∀ c, Q c = 0) :
    ∑ a₀ : Fin M, (if ∀ c, (P c + if (a₀ : ℕ) ≤ c then Q (c - a₀) else 0) = 0 then 1 else 0) ≤ 1 := by
  rw [← Finset.card_filter]
  refine Finset.card_le_one.2 fun u hu v hv => ?_
  replace hu := (mem_filter.1 hu).2
  replace hv := (mem_filter.1 hv).2
  by_cases hQ : ∀ c, Q c = 0
  · exfalso
    refine (h.resolve_right (not_not.2 hQ)) fun c => ?_
    have := hu c
    simpa [hQ] using this
  have ex : ∃ c, Q c ≠ 0 := not_forall.1 hQ
  have key (u v : Fin M) (hu : ∀ c, (P c + if (u : ℕ) ≤ c then Q (c - u) else 0) = 0)
      (hv : ∀ c, (P c + if (v : ℕ) ≤ c then Q (c - v) else 0) = 0) : ¬(u : ℕ) < v := fun lt => by
    have h1 := hu (u + Nat.find ex)
    have h2 := hv (u + Nat.find ex)
    rw [ite_eq_left (Nat.le_add_right ..), Nat.add_sub_cancel_left] at h1
    have h3 : (if (v : ℕ) ≤ u + Nat.find ex then Q (u + Nat.find ex - v) else 0) = 0 := by
      split_ifs with le
      · exact not_not.1 (Nat.find_min ex (by omega))
      · rfl
    rw [h3, add_zero] at h2
    rw [h2, zero_add] at h1
    exact Nat.find_spec ex h1
  have := key u v hu hv
  have := key v u hv hu
  exact Fin.ext (by omega)

theorem few_bad (n : ℕ) (W : (Fin n → F2) → F2) (hW : W ≠ 0) :
    M * ∑ a : Fin n → Fin M, (if ∀ c, push W a c = 0 then 1 else 0) ≤ n * M ^ n := by
  induction n with
  | zero =>
    rw [sum_eq_zero fun a _ => ite_eq_right fun h => hW (funext fun x => ?_)]
    · simp
    · have := h 0
      unfold push at this
      rw [Finset.sum_eq_single x (fun y _ hy => (hy (funext nofun)).elim) (fun h => (h (mem_univ _)).elim), ite_eq_left (by simp [wt])] at this
      exact this
  | succ n ih =>
    obtain ⟨b, hb⟩ : ∃ b, (fun x : Fin n → F2 => W (Fin.cons b x)) ≠ 0 := by
      by_contra! all
      refine hW (funext fun z => ?_)
      have := congrFun (all (z 0)) (Fin.tail z)
      rwa [Fin.cons_self_tail] at this
    have ih := ih _ hb
    rw [sum_cons, sum_comm]
    simp only [push_cons]
    have each (a : Fin n → Fin M) : ∑ a₀ : Fin M, (if ∀ c, (push (fun x => W (Fin.cons 0 x)) a c +
        if (a₀ : ℕ) ≤ c then push (fun x => W (Fin.cons 1 x)) a (c - a₀) else 0) = 0 then 1 else 0) ≤
        M * (if ∀ c, push (fun x => W (Fin.cons b x)) a c = 0 then 1 else 0) + 1 := by
      split_ifs with h
      · refine (Finset.sum_le_sum (g := fun _ => 1) fun a₀ _ => by split_ifs <;> omega).trans ?_
        simp
      · rw [mul_zero, zero_add]
        refine one_shift _ _ ?_
        rcases F2.eq_zero_or_one b with rfl | rfl
        exacts [.inl h, .inr h]
    have all := Finset.sum_le_sum (s := univ) fun a _ => each a
    rw [sum_add_distrib, ← mul_sum] at all
    simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul, mul_one] at all
    calc _ ≤ M * (n * M ^ n + M ^ n) := Nat.mul_le_mul_left M (all.trans (Nat.add_le_add_right ih _))
      _ = _ := by ring

theorem wt_le (a : Fin n → Fin M) (x : Fin n → F2) : wt a x ≤ n * M := by
  refine (Finset.sum_le_sum (g := fun _ => M) fun i _ => ?_).trans (by simp)
  have := (a i).2
  split_ifs <;> omega

/-- The table whose entry at a point is read off from the weight of that point. -/
def shift (a : Fin n → Fin M) (g : Fin (n * M + 1) → F2) : Table (Fin n) :=
  fun x => g ⟨wt a x, Nat.lt_succ_of_le (wt_le a x)⟩

theorem chi_shift (W : (Fin n → F2) → F2) (a : Fin n → Fin M) (g : Fin (n * M + 1) → F2) :
    chi W (shift a g) = chi (fun c : Fin (n * M + 1) => push W a c) g := by
  unfold chi push shift
  congr 1
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single ⟨wt a x, Nat.lt_succ_of_le (wt_le a x)⟩ (fun c _ hc => ?_) (by simp), ite_eq_left rfl]
  rw [ite_eq_right fun e => hc (Fin.ext e.symm), zero_mul]

theorem bias_shift (n : ℕ) (W : (Fin n → F2) → F2) (hW : W ≠ 0) :
    2 * ∑ ω : (Fin n → Fin (2 * n + 1)) × (Fin (n * (2 * n + 1) + 1) → F2), chi W (shift ω.1 ω.2) ≤
      Fintype.card ((Fin n → Fin (2 * n + 1)) × (Fin (n * (2 * n + 1) + 1) → F2)) := by
  rw [Fintype.sum_prod_type' (fun a g => chi W (shift a g)), Fintype.card_prod]
  have orthogonal (U : Fin (n * (2 * n + 1) + 1) → F2) :
      ∑ g, chi U g = if U = 0 then (Fintype.card (Fin (n * (2 * n + 1) + 1) → F2) : ℝ) else 0 := by convert orth U
  simp only [chi_shift, orthogonal]
  generalize hL : Fintype.card (Fin (n * (2 * n + 1) + 1) → F2) = L
  have each (a : Fin n → Fin (2 * n + 1)) :
      (if (fun c : Fin (n * (2 * n + 1) + 1) => push W a c) = 0 then (L : ℝ) else 0) =
        L * ((if ∀ c, push W a c = 0 then 1 else 0 : ℕ) : ℝ) := by
    have : (fun c : Fin (n * (2 * n + 1) + 1) => push W a c) = 0 ↔ ∀ c, push W a c = 0 := by
      refine ⟨fun h c => ?_, fun h => funext fun c => h c⟩
      by_cases hc : c < n * (2 * n + 1) + 1
      · exact congrFun h ⟨c, hc⟩
      · refine sum_eq_zero fun x _ => ite_eq_right fun e => hc ?_
        have := wt_le a x
        omega
    by_cases h : ∀ c, push W a c = 0
    · rw [ite_eq_left (this.2 h), ite_eq_left h]; simp
    · rw [ite_eq_right (mt this.1 h), ite_eq_right h]; simp
  simp only [each]
  rw [← mul_sum, ← Nat.cast_sum]
  have few := few_bad (M := 2 * n + 1) n W hW
  simp only [Fintype.card_fun, Fintype.card_fin]
  generalize (∑ a : Fin n → Fin (2 * n + 1), if ∀ c, push W a c = 0 then 1 else 0) = B at *
  generalize (2 * n + 1) ^ n = P at *
  have half : 2 * B ≤ P := by
    have : (2 * n + 1) * (2 * B) ≤ (2 * n + 1) * P :=
      calc _ = 2 * ((2 * n + 1) * B) := by ring
        _ ≤ 2 * (n * P) := Nat.mul_le_mul_left 2 few
        _ ≤ 2 * (n * P) + P := Nat.le_add_right ..
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left this (Nat.succ_pos _)
  have : 2 * (L * B) ≤ P * L :=
    calc _ = 2 * B * L := by ring
      _ ≤ _ := Nat.mul_le_mul_right L half
  exact_mod_cast this

theorem formsN_shift {t : ℕ} (ht : 2 ≤ t) (a : Fin n → Fin M) (g : Fin (n * M + 1) → F2) :
    FormsN (shift a g) t (n * M + 1) := fun D hD => by
  let j₀ : Fin t := ⟨0, by omega⟩
  let j₁ : Fin t := ⟨1, by omega⟩
  have apart : Disjoint (D j₀) (D j₁) := hD (show j₀ ≠ j₁ from fun e => by simpa [j₀, j₁] using congrArg Fin.val e)
  let out (x : Fin n → F2) : ℕ := ∑ i, if i ∈ D j₀ then 0 else if x i = 1 then (a i : ℕ) else 0
  let inn (x : Fin n → F2) : ℕ := ∑ i, if i ∈ D j₀ then (if x i = 1 then (a i : ℕ) else 0) else 0
  have split (x) : wt a x = out x + inn x := by
    simp only [out, inn, wt, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> omega
  let g' (c : ℕ) : F2 := if h : c < n * M + 1 then g ⟨c, h⟩ else 0
  have term (c : Fin (n * M + 1)) : ProdSum D (1 * 1)
      ((fun x => if out x = c then (1 : F2) else 0) * fun x => g' (c + inn x)) := by
    refine ProdSum.mul (.of_mem_Bl (j := j₀) fun x x' e => ?_) (.of_mem_Bl (j := j₁) fun x x' e => ?_)
    · have : out x = out x' := sum_congr rfl fun i _ => by
        split_ifs with h h1 h2 h2
        · rfl
        · rfl
        · exact (h2 (e i h ▸ h1)).elim
        · exact (h1 ((e i h).symm ▸ h2)).elim
        · rfl
      simp only [this]
    · have : inn x = inn x' := sum_congr rfl fun i _ => by
        by_cases h : i ∈ D j₀
        · rw [ite_eq_left h, ite_eq_left h, e i (disjoint_left.1 apart h)]
        · rw [ite_eq_right h, ite_eq_right h]
      simp only [this]
  have := ProdSum.sum univ fun c _ => term c
  rw [card_univ, Fintype.card_fin, mul_one, mul_one] at this
  convert this using 1
  funext x
  have le := wt_le a x
  have := split x
  rw [Finset.sum_apply, Finset.sum_eq_single (⟨out x, by omega⟩ : Fin (n * M + 1)) (fun c _ hc => ?_) (by simp)]
  · simp only [Pi.mul_apply, ite_true, one_mul, g', shift, ← this]
    rw [dite_eq_left (by omega)]
  · rw [Pi.mul_apply, ite_eq_right fun e => hc (Fin.ext e.symm), zero_mul]

end Pke.Natural
