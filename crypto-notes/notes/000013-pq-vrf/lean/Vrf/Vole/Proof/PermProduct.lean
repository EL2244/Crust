import Common.Tools.Mean
import Vrf.Core.Statement.Work
/-! # A product over the values of a random permutation

At distinct points the values of a uniform permutation fall into a set A almost as often as independent draws do. -/
noncomputable section
namespace Vrf.Vole
open Classical Common Finset
open scoped ENNReal
variable {X : Type} [Fintype X]

theorem sum_perm_prod (A : Finset X) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) {N : ℕ} {l : List X} (hl : l.Nodup) (hN : l.length ≤ N) :
    ∑ π : Equiv.Perm X, (l.map fun x => if π x ∈ A then s else 1).prod ≤
      Fintype.card (Equiv.Perm X) * (1 - (A.card - N : ℕ) / Fintype.card X * (1 - s)) ^ l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.nodup_cons] at hl
    rw [List.length_cons] at hN
    set c : ℝ := 1 - (A.card - N : ℕ) / Fintype.card X * (1 - s) with hc
    set G := fun π : Equiv.Perm X => (l.map fun x => if π x ∈ A then s else 1).prod with hG
    have G0 : ∀ π, 0 ≤ G π := fun π => List.prod_nonneg fun a ha => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 ha
      split <;> [exact s0; exact zero_le_one]
    set Y := l.toFinsetᶜ with hY
    have hx : x ∈ Y := by simpa [hY] using hl.1
    have Ypos : (0 : ℝ) < Y.card := by exact_mod_cast card_pos.2 ⟨x, hx⟩
    have Yle : (Y.card : ℝ) ≤ Fintype.card X := by exact_mod_cast card_le_univ Y
    have swap : ∀ y ∈ Y, ∑ π : Equiv.Perm X, (if π x ∈ A then s else 1) * G π = ∑ π : Equiv.Perm X, (if π y ∈ A then s else 1) * G π := by
      intro y hy
      rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap x y))]
      refine sum_congr rfl fun π _ => ?_
      simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply, Equiv.swap_apply_left, hG]
      congr 2
      refine List.map_congr_left fun z hz => ?_
      simp only [Equiv.swap_apply_of_ne_of_ne (fun e : z = x => hl.1 (e ▸ hz)) fun e : z = y => by simp [hY, ← e, hz] at hy]
    have each : ∀ π : Equiv.Perm X, ∑ y ∈ Y, (if π y ∈ A then s else 1) ≤ Y.card * c := fun π => by
      have k : A.card - N ≤ (Y.filter (π · ∈ A)).card := by
        have h1 : (univ.filter (π · ∈ A)).card = A.card := card_bijective π π.bijective (by simp)
        have h2 : univ.filter (π · ∈ A) ⊆ Y.filter (π · ∈ A) ∪ l.toFinset := fun y hy => by
          by_cases e : y ∈ l <;> simp_all
        have := (card_le_card h2).trans (card_union_le _ _)
        have := List.toFinset_card_le l
        omega
      have e : ∑ y ∈ Y, (if π y ∈ A then s else 1) = Y.card - (Y.filter (π · ∈ A)).card * (1 - s) := by
        rw [sum_ite, sum_const, sum_const, ← card_filter_add_card_filter_not (s := Y) (π · ∈ A)]; push_cast; ring
      have k' : ((A.card - N : ℕ) : ℝ) ≤ (Y.filter (π · ∈ A)).card := by exact_mod_cast k
      have : Y.card * ((A.card - N : ℕ) / Fintype.card X : ℝ) ≤ (Y.filter (π · ∈ A)).card := by
        rw [mul_div_assoc', div_le_iff₀ (Ypos.trans_le Yle), mul_comm]; gcongr
      rw [e, hc]; nlinarith
    have c0 : 0 ≤ c := by
      have := (sum_nonneg fun y _ => by split <;> [exact s0; exact zero_le_one]).trans (each 1)
      exact (mul_nonneg_iff_of_pos_left Ypos).1 this
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    refine le_of_mul_le_mul_left ?_ Ypos
    calc _ = ∑ y ∈ Y, ∑ π : Equiv.Perm X, (if π y ∈ A then s else 1) * G π := by rw [← sum_congr rfl swap, sum_const, nsmul_eq_mul]
      _ = ∑ π : Equiv.Perm X, (∑ y ∈ Y, if π y ∈ A then s else 1) * G π := by rw [sum_comm]; simp only [sum_mul]
      _ ≤ ∑ π : Equiv.Perm X, Y.card * c * G π := sum_le_sum fun π _ => mul_le_mul_of_nonneg_right (each π) (G0 π)
      _ ≤ _ := by
        rw [← mul_sum, mul_assoc, pow_succ', mul_left_comm (Fintype.card (Equiv.Perm X) : ℝ)]
        gcongr
        exact ih hl.2 (by omega)
theorem mean_perm_prod (A : Finset X) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) {l : List X} (hl : l.Nodup) :
    mean (unif (Equiv.Perm X)) (fun π => (l.map fun x => if π x ∈ A then ENNReal.ofReal s else 1).prod) ≤
      .ofReal ((1 - (A.card - l.length : ℕ) / Fintype.card X * (1 - s)) ^ l.length) := by
  have e : ∀ π : Equiv.Perm X, (l.map fun x => if π x ∈ A then ENNReal.ofReal s else 1).prod =
      .ofReal (l.map fun x => if π x ∈ A then s else 1).prod ∧ 0 ≤ (l.map fun x => if π x ∈ A then s else 1).prod := fun π => by
    clear hl
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.map_cons, List.prod_cons, ih.1]
      split
      · exact ⟨(ENNReal.ofReal_mul s0).symm, mul_nonneg s0 ih.2⟩
      · simp [ih.2]
  rw [mean_unif, ENNReal.div_le_iff (by simp) (by simp), mul_comm, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  simp only [(e _).1]
  rw [← ENNReal.ofReal_sum_of_nonneg fun π _ => (e π).2]
  exact ENNReal.ofReal_le_ofReal (sum_perm_prod A s0 s1 hl le_rfl)
theorem mean_unif_eval {K X : Type} [Fintype K] [Fintype X] [Nonempty X] (k : K) (φ : X → ℝ≥0∞) :
    mean (unif (K → X)) (fun f => φ (f k)) = mean (unif X) φ := by
  rw [← mean_unif_congr (Equiv.funSplitAt k X).symm, mean_unif_prod]
  simp
/-- The same under one key of an ideal cipher, for a set with at least m blocks. -/
theorem mean_cipher_prod {K : Type} [Fintype K] (k : K) (p : X → Prop) [DecidablePred p] {m : ℕ} (hm : m ≤ Nat.card {x // p x})
    {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) {l : List X} (hl : l.Nodup) :
    mean (Core.idealCipher K X).start (fun π => (l.map fun x => if p (π k x) then ENNReal.ofReal s else 1).prod) ≤
      .ofReal ((1 - (m - l.length : ℕ) / Fintype.card X * (1 - s)) ^ l.length) := by
  have := mean_perm_prod (univ.filter p) s0 s1 hl
  simp only [mem_filter, mem_univ, true_and] at this
  refine (mean_unif_eval k fun π : Equiv.Perm X => (l.map fun x => if p (π x) then ENNReal.ofReal s else 1).prod).le.trans
    (this.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (sub_nonneg.2 (mul_le_one₀ (div_le_one_of_le₀ ?_ (by positivity))
      (sub_nonneg.2 s1) (sub_le_self _ s0))) ?_ _)))
  · exact_mod_cast (Nat.sub_le _ _).trans (card_le_univ _)
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hm
    gcongr
end Vrf.Vole
