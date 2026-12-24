import Reproof.HashTableTests
/-! The lower bound for short seeds when roots of subtrees are shown (Theorem 5(c)). -/
open Finset Classical
noncomputable section
namespace Reproofs.ShownLeak
open Reproofs Reproofs.Law
attribute [local irreducible] Law.E Law.bind Law.map Law.pi Law.unif Law.ret
variable {Y Z : Type} [Finite Y] [Finite Z] [Nonempty Z]

theorem two_pts {x x' : Y} (h : x ≠ x') :
    ((unif (Y → Z)).E fun t => if t x = t x' then 1 else 0) = (Nat.card Z : ℝ)⁻¹ := by
  rw [← swap_fst (β := Z) (fun q => (Function.update q.1 x q.2, q.1 x)) (fun q => by simp),
    ← E_const (unif (Y → Z)) (Nat.card Z : ℝ)⁻¹]
  refine E_congr _ fun t => ?_
  simp [Function.update_of_ne h.symm, E_ite]

theorem cons_E {T : Type} [Finite T] [Nonempty T] (n : ℕ) (φ : T → (Fin n → T) → ℝ) :
    ((unif (Fin (n + 1) → T)).E fun H => φ (H 0) (Fin.tail H))
      = (unif T).E fun t => (unif (Fin n → T)).E (φ t) := by
  rw [← E_unif_prod fun q => φ q.1 q.2]
  exact E_unif_equiv (Fin.consEquiv fun _ => T).symm fun q => φ q.1 q.2

theorem climb_coll (n : ℕ) : ∀ (mk mk' : ℕ → Z → Y) (x x' : Y), x ≠ x' →
    (∀ i d d', mk i d = mk' i d' → d = d') →
    ((unif (Fin (n + 1) → Y → Z)).E fun H => if climb n H mk x = climb n H mk' x' then 1 else 0)
      ≤ (n + 1 : ℕ) * (Nat.card Z : ℝ)⁻¹ := by
  induction n with
  | zero =>
    intro mk mk' x x' h _
    have := cons_E 0 fun (t : Y → Z) _ => if t x = t x' then (1 : ℝ) else 0
    simp only [E_const, two_pts h] at this
    exact (le_of_eq this).trans (by simp)
  | succ n ih =>
    intro mk mk' x x' h hm
    have := cons_E (n + 1) fun (t : Y → Z) H => if climb n H (fun i => mk (i + 1)) (mk 0 (t x))
      = climb n H (fun i => mk' (i + 1)) (mk' 0 (t x')) then (1 : ℝ) else 0
    refine (le_of_eq this).trans ?_
    refine (E_mono _ (g := fun t => (if t x = t x' then 1 else 0) + (n + 1 : ℕ) * (Nat.card Z : ℝ)⁻¹)
      fun t => ?_).trans (le_of_eq (by rw [E_add, E_const, two_pts h]; push_cast; ring))
    split_ifs with e
    · exact (E_le _ (c := 1) fun H => by split_ifs <;> norm_num).trans (le_add_of_nonneg_right (by positivity))
    · rw [zero_add]; exact ih _ _ _ _ (fun a => e (hm _ _ _ a)) fun i => hm (i + 1)

theorem Paths.shown_leak_paths {D O J R : Type} [Fintype J] (S : Paths D O J R Y Z) (ν : Law R) (μ : Bool → Law D)
    {i₁ : ℕ} (hi : ∀ j, S.ht j < i₁) :
    1 - (μ true).w.support.card * (i₁ * (Nat.card Z : ℝ)⁻¹) ^ Fintype.card J
      ≤ SD (S.world ν (μ false) false) (S.world ν (μ true) true) := by
  have := le_SD (S.world ν (μ false) false) (S.world ν (μ true) true)
    (fun x => if ∃ q ∈ (μ true).w.support, x.2.2.1 = S.pub q ∧ ∀ j,
      x.2.2.2 j = climb (S.ht j) (x.2.1 j) (S.put x.1 true q j) (S.leaf true q j) then 1 else 0)
    (fun x => by split_ifs <;> norm_num) (fun x => by split_ifs <;> norm_num)
  refine le_trans ?_ ((neg_le_abs _).trans this)
  simp only [Paths.world, E_bind, E_map, neg_sub]
  refine sub_le_sub (le_of_eq ?_) (E_le _ fun r => ?_)
  · rw [← E_const ν 1]; refine E_congr _ fun r => ?_
    rw [← E_const (unif (∀ j, Fin (S.ht j + 1) → Y → Z)) 1]; refine E_congr _ fun H => ?_
    rw [← E_const (μ true) 1]; refine E_congr' _ fun p hp => ?_
    rw [ite_eq_left ⟨p, Finsupp.mem_support_iff.mpr hp, rfl, fun _ => rfl⟩]; simp
  rw [E_comm]
  refine E_le _ fun p => (E_mono _ (g := fun H => ∑ q ∈ (μ true).w.support, if S.pub p = S.pub q then
    ∏ j, if climb (S.ht j) (H j) (S.put r false p j) (S.leaf false p j)
      = climb (S.ht j) (H j) (S.put r true q j) (S.leaf true q j) then 1 else 0 else 0) fun H => ?_).trans ?_
  · have n : ∀ q ∈ (μ true).w.support, (0 : ℝ) ≤ if S.pub p = S.pub q then
        ∏ j, if climb (S.ht j) (H j) (S.put r false p j) (S.leaf false p j)
          = climb (S.ht j) (H j) (S.put r true q j) (S.leaf true q j) then 1 else 0 else 0 := fun q _ => by
      split_ifs
      · exact prod_nonneg fun _ _ => by split_ifs <;> norm_num
      · rfl
    by_cases h : ∃ q ∈ (μ true).w.support, S.pub p = S.pub q ∧ ∀ j,
        climb (S.ht j) (H j) (S.put r false p j) (S.leaf false p j)
          = climb (S.ht j) (H j) (S.put r true q j) (S.leaf true q j)
    · rw [ite_eq_left h]; obtain ⟨q, hq, e, e'⟩ := h
      exact le_trans (by simp [e, e']) (single_le_sum n hq)
    · rw [ite_eq_right h]; exact sum_nonneg n
  · rw [E_sum, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun q _ => ?_
    by_cases e : S.pub p = S.pub q
    · simp only [ite_eq_left e]
      rw [← pi_unif, E_pi_prod (fun j => unif (Fin (S.ht j + 1) → Y → Z)) fun j G =>
        if climb (S.ht j) G (S.put r false p j) (S.leaf false p j)
          = climb (S.ht j) G (S.put r true q j) (S.leaf true q j) then (1 : ℝ) else 0,
        ← card_univ, ← prod_const]
      refine prod_le_prod₀ (fun j _ => E_nonneg _ fun _ => by split_ifs <;> norm_num) fun j _ =>
        (climb_coll _ _ _ _ _ (S.ne p q j e) fun i d d' a => ?_).trans ?_
      · rw [← S.get_put r false p j i d, a, S.get_put]
      · have : ((S.ht j + 1 : ℕ) : ℝ) ≤ i₁ := by exact_mod_cast hi j
        gcongr
    · simp only [ite_eq_right e, E_const]; positivity
end Reproofs.ShownLeak
