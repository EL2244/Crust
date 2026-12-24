import Common.Tools.Mean
import Common.Tools.Product
import Common.Prog
/-! # Counting: tables, homomorphisms, permutations and ciphers that agree with given entries -/
noncomputable section
namespace Vrf.Ideal
open Common Classical Function Finset
open scoped ENNReal

section Table
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [Nonempty B]
/-- One value of a uniform table may be drawn first. -/
theorem mean_table_update (a : A) (F : (A → B) → ℝ≥0∞) :
    mean (unif (A → B)) F = mean (unif B) fun v => mean (unif (A → B)) fun g => F (update g a v) := by
  let e : (A → B) × B ≃ (A → B) × B := Involutive.toPerm (fun x => (update x.1 a x.2, x.1 a)) fun x => by simp
  have h := mean_unif_equiv e fun x => F x.1
  rw [mean_unif_prod, mean_unif_prod] at h
  rw [mean_comm]; simp only [mean_const] at h; exact h.symm
omit [Fintype A] [DecidableEq A] in
theorem mean_unif_eq (b : B) : mean (unif B) (fun v => ind (v = b)) = (Fintype.card B : ℝ≥0∞)⁻¹ := by
  rw [mean_ind_eq, unif_apply]
/-- A uniform table agrees with `n` given values with chance `1 / |B|^n`. -/
theorem table_agrees (E : Finset A) (f : A → B) :
    mean (unif (A → B)) (fun g => ind (∀ a ∈ E, g a = f a)) = (Fintype.card B : ℝ≥0∞)⁻¹ ^ E.card := by
  induction E using Finset.induction with
  | empty => simp
  | insert a E ha ih =>
    rw [mean_table_update a, card_insert_of_notMem ha, pow_succ', ← ih, ← mean_unif_eq (f a), ← mean_mul_const]
    refine mean_congr _ fun v _ => ?_
    rw [← mean_mul]; refine mean_congr _ fun g _ => ?_
    rw [← ind_and]; refine ind_congr ?_
    simp only [forall_mem_insert, update_self]
    exact and_congr_right fun _ => forall₂_congr fun x hx => by rw [update_of_ne (by rintro rfl; exact ha hx)]
end Table

section Hom
variable {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype G]
/-- A homomorphism of a uniform element takes each value with chance at most one over the size of its image. -/
theorem hom_hits (φ : G →+ H) (c : H) : mean (unif G) (fun v => ind (φ v = c)) ≤ (Nat.card φ.range : ℝ≥0∞)⁻¹ := by
  by_cases hc : ∃ u, φ u = c
  · obtain ⟨u, rfl⟩ := hc
    have e : Fintype.card G = Nat.card φ.range * Nat.card φ.ker := by
      rw [← Nat.card_eq_fintype_card, AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker,
        Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv]
    rw [← mean_unif_equiv (Equiv.addRight u)]
    have := mean_unif_set (α := G) φ.ker (Nat.card φ.ker) (by
      rw [← Set.Finite.cast_ncard_eq (Set.toFinite _), ← Nat.card_coe_set_eq]; rfl)
    simp only [Equiv.coe_addRight, map_add, add_eq_right]
    refine le_trans (le_of_eq_of_le rfl this) ?_
    have k0 : (Nat.card φ.ker : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    rw [e, Nat.cast_mul, div_eq_mul_inv, ENNReal.mul_inv (Or.inr (by simp)) (Or.inl (by simp)), mul_left_comm,
      ENNReal.mul_inv_cancel k0 (by simp), mul_one]
  · rw [(mean_ind_eq_zero _ _).2 fun v _ h => hc ⟨v, h⟩]; exact zero_le
end Hom

section Perm
variable {B : Type} [Fintype B]
/-- The permutation holds the entries. -/
def Holds (S : Set (B × B)) (P : Equiv.Perm B) : Prop := ∀ e ∈ S, P e.1 = e.2
omit [Fintype B] in
theorem holds_insert {S : Set (B × B)} {x y : B} {P} : Holds (insert (x, y) S) P ↔ Holds S P ∧ P x = y := by
  simp [Holds, and_comm]
theorem holds_swap (S : Set (B × B)) {x y y' : B} (hy : ∀ e ∈ S, e.2 ≠ y) (hy' : ∀ e ∈ S, e.2 ≠ y') :
    mean (unif (Equiv.Perm B)) (fun P => ind (Holds S P ∧ P x = y')) =
      mean (unif (Equiv.Perm B)) fun P => ind (Holds S P ∧ P x = y) := by
  rw [← mean_unif_equiv (Equiv.mulLeft (Equiv.swap y y'))]
  refine mean_congr _ fun P _ => ind_congr (and_congr (forall₂_congr fun e he => ?_) ?_)
  · simp [Equiv.swap_apply_eq_iff, Equiv.swap_apply_of_ne_of_ne (hy e he) (hy' e he)]
  · simp [Equiv.swap_apply_eq_iff]
/-- One more entry, new on both sides, divides the chance by the number of free outputs. -/
theorem holds_step (S : Set (B × B)) {x y : B} (hx : ∀ e ∈ S, e.1 ≠ x) (hy : ∀ e ∈ S, e.2 ≠ y)
    (F : Finset B) (hF : ∀ y', y' ∈ F ↔ ∀ e ∈ S, e.2 ≠ y') :
    mean (unif (Equiv.Perm B)) (fun P => ind (Holds S P)) =
      F.card * mean (unif (Equiv.Perm B)) fun P => ind (Holds (insert (x, y) S) P) := by
  simp only [holds_insert]
  rw [← nsmul_eq_mul, ← sum_const, ← sum_congr rfl fun y' h => holds_swap S (x := x) hy ((hF _).1 h), ← mean_sum]
  refine mean_congr _ fun P _ => ?_
  by_cases h : Holds S P
  · rw [sum_eq_single (P x) (fun y' _ n => ind_neg fun e => n e.2.symm), ind_pos h, ind_pos ⟨h, rfl⟩]
    exact fun n => absurd ((hF _).2 fun e he c => hx e he (P.injective ((h e he).trans c))) n
  · simp [h]
theorem holds_step_le (S : Set (B × B)) {x y : B} (hx : ∀ e ∈ S, e.1 ≠ x) (hy : ∀ e ∈ S, e.2 ≠ y) :
    (Fintype.card B : ℝ≥0∞)⁻¹ * mean (unif (Equiv.Perm B)) (fun P => ind (Holds S P)) ≤
      mean (unif (Equiv.Perm B)) fun P => ind (Holds (insert (x, y) S) P) := by
  have : Nonempty B := ⟨x⟩
  rw [holds_step S hx hy (univ.filter fun y' => ∀ e ∈ S, e.2 ≠ y') (by simp), ← mul_assoc]
  refine mul_le_of_le_one_left zero_le ?_
  rw [← ENNReal.inv_mul_cancel (a := Fintype.card B) (by simp) (by simp)]
  gcongr; exact card_le_univ _

/-- **The counting lemma.** A uniform permutation of `N` points agrees with `n` given entries, distinct on both sides, with
chance `1 / (N (N - 1) ⋯ (N - n + 1))`. -/
theorem perm_count (S : Finset (B × B)) (h₁ : Set.InjOn Prod.fst (S : Set (B × B))) (h₂ : Set.InjOn Prod.snd (S : Set (B × B))) :
    mean (unif (Equiv.Perm B)) (fun P => ind (∀ e ∈ S, P e.1 = e.2)) = ((Fintype.card B).descFactorial S.card : ℝ≥0∞)⁻¹ := by
  induction S using Finset.induction with
  | empty => simp
  | insert e S he ih =>
    rw [coe_insert] at h₁ h₂
    have a₁ := (Set.injOn_insert (by simpa using he)).1 h₁
    have a₂ := (Set.injOn_insert (by simpa using he)).1 h₂
    have hy : ∀ e' ∈ (S : Set (B × B)), e'.2 ≠ e.2 := fun e' m c => a₂.2 ⟨e', m, c⟩
    have st := holds_step (S : Set (B × B)) (x := e.1) (fun e' m c => a₁.2 ⟨e', m, c⟩) hy (S.image Prod.snd)ᶜ
      fun y => by simp only [mem_compl, mem_image, not_exists, not_and, mem_coe]
    have c : ((S.image Prod.snd)ᶜ).card = Fintype.card B - S.card := by rw [card_compl, card_image_of_injOn a₂.1]
    have c0 : Fintype.card B - S.card ≠ 0 := by
      rw [← c]; exact (card_pos.2 ⟨e.2, by simpa only [mem_compl, mem_image, not_exists, not_and, mem_coe] using hy⟩).ne'
    rw [c] at st
    have ih' := (ih a₁.1 a₂.1).symm.trans st
    rw [card_insert_of_notMem he, Nat.descFactorial_succ, Nat.cast_mul,
      ENNReal.mul_inv (Or.inr (by simp)) (Or.inl (by simp)), ih', ← mul_assoc,
      ENNReal.inv_mul_cancel (by exact_mod_cast c0) (by simp), one_mul]
    simp [Holds]

variable {K : Type} [Fintype K] [DecidableEq K]
theorem mean_unif_pi {C : Type} [Fintype C] [Nonempty C] (F : K → C → ℝ≥0∞) :
    mean (unif (K → C)) (fun E => ∏ k, F k (E k)) = ∏ k, mean (unif C) (F k) := by
  simp only [mean, ← Subgaussian.tsum_pi, prod_mul_distrib, unif_apply]
  refine tsum_congr fun E => ?_
  simp [ENNReal.inv_pow]
/-- The counting lemma for a cipher, key by key: `S k` lists the entries under the key `k`. -/
theorem cipher_count (S : K → Finset (B × B)) (h₁ : ∀ k, Set.InjOn Prod.fst (S k : Set (B × B)))
    (h₂ : ∀ k, Set.InjOn Prod.snd (S k : Set (B × B))) :
    mean (unif (K → Equiv.Perm B)) (fun E => ind (∀ k, ∀ e ∈ S k, E k e.1 = e.2)) =
      ∏ k, ((Fintype.card B).descFactorial (S k).card : ℝ≥0∞)⁻¹ := by
  refine Eq.trans (mean_congr _ fun E _ => ?_) ((mean_unif_pi fun k (P : Equiv.Perm B) =>
    ind (∀ e ∈ S k, P e.1 = e.2)).trans (prod_congr rfl fun k _ => perm_count _ (h₁ k) (h₂ k)))
  by_cases h : ∀ k, ∀ e ∈ S k, E k e.1 = e.2
  · rw [ind_pos h, prod_eq_one fun k _ => ind_pos (h k)]
  · rw [ind_neg h]; obtain ⟨k, n⟩ := not_forall.1 h
    exact (prod_eq_zero (mem_univ k) (ind_neg n)).symm
end Perm

end Vrf.Ideal
