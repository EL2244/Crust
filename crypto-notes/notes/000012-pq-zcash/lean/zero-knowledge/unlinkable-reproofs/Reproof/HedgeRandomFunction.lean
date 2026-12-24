import Reproof.LazySampling
/-! Hedged attempts (Theorem 8(b)), with a random function in place of the keyed one. -/
open Finset Classical
noncomputable section
namespace Reproofs
open Law
attribute [local irreducible] Law.E Law.bind Law.map Law.pi Law.unif Law.ret

theorem Pr_inj {α β T : Type} [Finite β] [Finite T] [AddCommGroup T] (S : Finset α) (φ : α → β)
    (h : Set.InjOn φ S) (z : α → T) :
    ((unif (β → T)).E fun F => ind (∀ a ∈ S, F (φ a) = z a)) = (Nat.card (S → T) : ℝ)⁻¹ := by
  rw [← w_unif fun a : S => z a, ← map_unif_surj (fun (F : β → T) (a : S) => F (φ a)) (fun _ _ => rfl)
    fun y => ⟨Function.extend (fun a : S => φ a) y 0, funext fun a =>
      Function.Injective.extend_apply (fun a b e => Subtype.ext (h a.2 b.2 e)) _ _ a⟩, w_map, Pr_ind]
  exact E_congr _ fun F => by simp only [funext_iff, Subtype.forall]

variable {In T₀ T₁ Req Ans : Type} [Finite In] [Finite T₀] [Finite T₁] [AddCommGroup T₀]
  [AddCommGroup T₁] {R : ℕ}
def outer (F₁ : In × T₁ → T₀) (a : In × T₀ × T₁) : In × T₀ := (a.1, a.2.1 + F₁ (a.1, a.2.2))

omit [AddCommGroup T₁] in
theorem pair_coll {a a' : In × T₀ × T₁} (h : a ≠ a') :
    ((unif (In × T₁ → T₀)).E fun F₁ => ind (outer F₁ a = outer F₁ a'))
      ≤ ind (a.1 = a'.1) * (Nat.card T₀ : ℝ)⁻¹ := by
  obtain ⟨i, s, t⟩ := a; obtain ⟨i', s', t'⟩ := a'
  by_cases e : i = i'
  swap
  · simp [outer, e, ind]
  subst e
  by_cases e : t = t'
  · subst e
    have : s ≠ s' := fun e => h (by rw [e])
    simp [outer, this, ind]
  rw [← w_unif (s' - s), ← map_unif_surj (fun F : In × T₁ → T₀ => F (i, t) - F (i, t'))
    (fun _ _ => by simp only [Pi.add_apply]; abel)
    fun y => ⟨Pi.single (i, t) y, by simp [Ne.symm e]⟩, w_map, Pr_ind]
  simp only [ind, ite_true, one_mul]
  refine E_mono _ fun F => ind_mono fun c => ?_
  have := congrArg Prod.snd c
  simp only [outer] at this
  rw [sub_eq_sub_iff_add_eq_add, add_comm, this]

omit [AddCommGroup T₁] in
theorem not_inj (S : Finset (In × T₀ × T₁)) (num : In → Fin R) {Q : ℕ}
    (hS : ∀ i, (S.filter fun a => num a.1 = i).card ≤ Q) :
    1 - R * Q ^ 2 / (2 * Nat.card T₀) ≤ (unif (In × T₁ → T₀)).E fun F₁ => ind (Set.InjOn (outer F₁) S) := by
  have a : ∀ F₁, 1 - (∑ x ∈ S.offDiag, ind (outer F₁ x.1 = outer F₁ x.2)) / 2
      ≤ ind (Set.InjOn (outer F₁) S) := fun F₁ => by
    by_cases c : Set.InjOn (outer F₁) S
    · have := sum_nonneg (s := S.offDiag) fun x _ => ind_nonneg (outer F₁ x.1 = outer F₁ x.2)
      simp only [ind, c, ite_true] at this ⊢; linarith
    · have c' := c
      simp only [Set.InjOn, not_forall] at c'
      obtain ⟨x, hx, y, hy, e, n⟩ := c'
      have := sum_le_sum_of_subset_of_nonneg (s := {(x, y), (y, x)}) (t := S.offDiag)
        (f := fun x => ind (outer F₁ x.1 = outer F₁ x.2))
        (by simp only [insert_subset_iff, singleton_subset_iff, mem_offDiag]
            exact ⟨⟨hx, hy, n⟩, hy, hx, Ne.symm n⟩) fun _ _ _ => ind_nonneg _
      rw [sum_pair (fun d => n (Prod.mk.inj d).1)] at this
      simp only [ind, c, e, ite_true, ite_false] at this ⊢; linarith
  refine le_trans ?_ (E_mono _ a)
  rw [E_sub, E_const, E_div, E_sum]
  have k : S.card ≤ R * Q := by
    simpa [mul_comm] using card_le_mul_card_image_of_maps_to (s := S) (t := univ)
      (f := fun a => num a.1) (by simp) Q fun i _ => hS i
  have b : ∑ x ∈ S.offDiag, ind (x.1.1 = x.2.1) ≤ R * Q ^ 2 := by
    refine (sum_le_sum_of_subset_of_nonneg (t := S ×ˢ S) (fun x hx => mem_product.mpr
      ⟨(mem_offDiag.mp hx).1, (mem_offDiag.mp hx).2.1⟩) fun _ _ _ => ind_nonneg _).trans ?_
    rw [sum_product]
    refine (sum_le_card_nsmul _ _ (Q : ℝ) fun x _ => ?_).trans ?_
    · refine (sum_le_sum (g := fun y => if num y.1 = num x.1 then 1 else 0) fun y _ => ?_).trans ?_
      · by_cases e : x.1 = y.1
        · simp [ind, e]
        · simp only [ind, e, ite_false]; split_ifs <;> norm_num
      · rw [sum_boole]; exact_mod_cast hS _
    · rw [nsmul_eq_mul, sq, ← mul_assoc]; gcongr; exact_mod_cast k
  have c := sum_le_sum (s := S.offDiag) fun x hx => pair_coll (mem_offDiag.mp hx).2.2
  rw [← sum_mul] at c
  have d := c.trans (mul_le_mul_of_nonneg_right b (by positivity))
  rw [mul_comm 2, ← div_div, div_eq_mul_inv _ (Nat.card T₀ : ℝ)]; linarith

theorem salt_base (p : Req → In × T₀ × T₁) (num : In → Fin R) {Q : ℕ} (l : List Req)
    (hl : ∀ i, (l.filter fun q => num (p q).1 = i).length ≤ Q) (L : List ((In × T₀ × T₁) × T₁))
    (hL : L.map Prod.fst = l.map p) :
    (1 - R * Q ^ 2 / (2 * Nat.card T₀)) * ((unif (In × T₀ × T₁ → T₁)).E fun f => ind (∀ e ∈ L, f e.1 = e.2))
      ≤ ((unif ((In × T₁ → T₀) × (In × T₀ → T₁))).map fun F (a : In × T₀ × T₁) =>
        saltDraw F.1 F.2 a.1 a.2).E fun f => ind (∀ e ∈ L, f e.1 = e.2) := by
  by_cases ex : ∃ y : In × T₀ × T₁ → T₁, ∀ e ∈ L, y e.1 = e.2
  swap
  · push Not at ex
    have : ∀ f : In × T₀ × T₁ → T₁, ¬ ∀ e ∈ L, f e.1 = e.2 := fun f h =>
      let ⟨e, a, b⟩ := ex f; b (h e a)
    simp only [ind, this, ite_false, E_const, mul_zero, le_refl]
  obtain ⟨y, hy⟩ := ex
  have e : ∀ f : In × T₀ × T₁ → T₁, (∀ e ∈ L, f e.1 = e.2) ↔ ∀ a ∈ (l.map p).toFinset, f a = y a := by
    intro f
    simp only [List.mem_toFinset, ← hL, List.forall_mem_map]
    exact forall₂_congr fun e he => by rw [hy e he]
  simp only [e, E_map, E_unif_prod]
  rw [Pr_inj _ (fun a => a) (Set.injOn_id _) y]
  refine le_trans (mul_le_mul_of_nonneg_right (not_inj (l.map p).toFinset num fun i => ?_)
    (by positivity)) ?_
  · refine le_trans (card_le_card (t := ((l.filter fun q => num (p q).1 = i).map p).toFinset)
      fun a ha => ?_) ((List.toFinset_card_le _).trans (by simpa using hl i))
    obtain ⟨a1, a2⟩ := mem_filter.mp ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp a1)
    exact List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_filter.mpr ⟨hq, by simpa using a2⟩))
  rw [← E_mul']
  refine E_mono _ fun F₁ => ?_
  by_cases c : Set.InjOn (outer F₁) (l.map p).toFinset
  · rw [← Pr_inj _ _ c fun a => y a - a.2.2, ind]
    simp only [c, ite_true, one_mul]
    exact E_mono _ fun F₂ => ind_mono fun h a ha => (eq_sub_iff_add_eq'.mp (h a ha))
  · rw [ind]; simp only [c, ite_false, zero_mul]; exact E_nonneg _ fun _ => ind_nonneg _

theorem adv_of_dom {p q : Law Bool} {η : ℝ} (h0 : 0 ≤ η)
    (h : ∀ g : Bool → ℝ, (∀ b, 0 ≤ g b) → (1 - η) * q.E g ≤ p.E g) : adv p q ≤ η := by
  have a := h (fun b => if b = true then 1 else 0) fun b => by split_ifs <;> norm_num
  have b := h (fun b => 1 - if b = true then 1 else 0) fun b => by split_ifs <;> norm_num
  have e : ∀ p : Law Bool, (p.E fun b => if b = true then 1 else 0) = p.w true := fun p => by
    rw [w_eq]; exact E_congr _ fun b => by congr
  have q1 : q.w true ≤ 1 := by rw [← e]; exact E_le _ fun b => by split_ifs <;> norm_num
  simp only [E_sub, E_const, e] at a b
  exact abs_le.mpr ⟨by nlinarith, by nlinarith [q.nonneg true]⟩

theorem salt_attempt_bound (Adv : Adversary Req Ans) (pr : Bool → Req → In × T₀ × T₁) (rc : In → T₁ → Ans)
    (num : In → Fin R) (Q n : ℕ)
    (hA : ∀ hist q, (Adv.ask hist).w (some q) ≠ 0 → TapeRule pr num Q (q :: hist.map Prod.fst))
    (O : Bool → Req → Law Ans) (D : Req → Law Ans) {ε ε' : ℝ} (h0 : 0 ≤ ε) (h0' : 0 ≤ ε')
    (hO : ∀ b q, DV ((unif T₁).map (rc (pr b q).1)) (O b q) ε') (hD : ∀ b q, DV (O b q) (D q) ε) :
    adv ((unif _).bind (saltedGame Adv pr rc n false)) ((unif _).bind (saltedGame Adv pr rc n true))
      ≤ √(2 * (n * ε)) + √(2 * (n * ε')) + R * Q ^ 2 / Nat.card T₀ := by
  have a : ∀ b, adv ((unif _).bind (saltedGame Adv pr rc n b))
      (memo Adv (pr b) (fun q => (unif T₁).map (rc (pr b q).1)) n []) ≤ R * Q ^ 2 / (2 * Nat.card T₀) := by
    intro b
    refine adv_of_dom (by positivity) fun g g0 => ?_
    have := hcoef Adv (pr b) (fun q => rc (pr b q).1) _ _ _ (TapeRule pr num Q) hA
      (fun l L ok hL => salt_base (pr b) num l (ok.2 b) L hL) g g0 n [] [] ⟨by simp, by simp⟩ rfl
    rw [← lazy Adv (pr b) (fun q => rc (pr b q).1) (fun q q' e => by rw [e]) g n [] 0 (by simp)]
    simpa [ind, saltedGame] using this
  have d := fun b => memo_dv Adv (pr b) h0 (hD b) (pr false) (fun hist q h e he => by
    have := (hA hist q h).1 e.1 (List.mem_cons_of_mem _ (List.mem_map_of_mem he)) q List.mem_cons_self
    cases b
    exacts [Iff.rfl, this.symm]) n []
  have o := fun b => (memo_dv Adv (pr b) h0' (hO b) (pr b) (fun _ _ _ _ _ => Iff.rfl) n []).adv
  refine (adv_three _ _ _ _).trans ((add_le_add (add_le_add ((adv_three _ _ _ _).trans (add_le_add
    (add_le_add (adv_two (d false) (d true)) (o false)) (o true))) (a false)) (a true)).trans
    (le_of_eq (by rw [← two_sqrt (n * ε')]; ring)))
end Reproofs
