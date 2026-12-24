import EKEM.Correctness.Independence
import EKEM.Scheme.Keys

/-! # Aborts (Step 1 of Proposition 10.3) -/

noncomputable section
namespace EKEM
open Module Finset

variable {C : Submodule F Word} {θ : Word} {A A' S S' J I : Finset (Fin n)}

/-! ## Key generation -/

/-- Every second block occurs unless some codeword lies in the second block. -/
theorem exists_block (hC : C.SelfDual) (h : ∀ y, ((0, 0, y) : Word) ∈ C → y = 0) (y : Block) :
    ∃ c ∈ C, block₂ c = y := by
  have ortho : (C.map secondBlock).ortho = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun y hy => h y (hC.mem_iff.2 fun c hc => ?_)
    rw [form_prod, form_prod c.2, map_zero, map_zero, zero_add, zero_add]
    exact hy _ ⟨c, hc, rfl⟩
  change y ∈ C.map secondBlock
  rw [← (C.map secondBlock).ortho_ortho, ortho, Submodule.ortho_bot]
  trivial

theorem pr_not_keyable (g : Mask n) :
    (uniformMatrix.pr fun T => ¬ ∀ t, Keyable (move g id id (graph T t))) ≤ 2 / 37 ^ 200 := by
  have bound {a b : ℕ} (h : a + 200 ≤ b) : ((37 ^ a : ℕ) : ℝ) * (1 / 37 ^ b) ≤ 1 / 37 ^ 200 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, one_mul]
    exact pow_le_pow_right₀ (by norm_num) h
  have := G_eq; have := half_eq; have := w_eq; have := R_eq
  have inBlock : (uniformMatrix.pr fun T => ∃ y, y ≠ 0 ∧ ((0, 0, y) : Word) ∈ matrixCode T) ≤ 1 / 37 ^ 200 := by
    refine (pr_exists_le_natCard (p := 1 / 37 ^ (half + w - 1)) _ fun y => ?_).trans ?_
    · by_cases zero : y = 0
      · exact (Law.pr_eq_zero _ fun _ h => h.1 zero).trans_le (by positivity)
      · exact (Law.pr_mono _ fun _ h => h.2).trans (pr_mem_matrixCode fun h => zero (congrArg (·.2.2) h))
    · rw [natCard_eq, finrank_block]
      exact bound (by omega)
  let word (z : Fin (half + w) → F) : Word := (wordIsometry g 1 1)⁻¹ (parts.symm (0, Fin.append z 0))
  have noX : (uniformMatrix.pr fun T => ∃ z, word z ≠ 0 ∧ word z ∈ matrixCode T) ≤ 1 / 37 ^ 200 := by
    refine (pr_exists_le_natCard (p := 1 / 37 ^ (R - 1)) _ fun z => ?_).trans ?_
    · by_cases zero : word z = 0
      · exact (Law.pr_eq_zero _ fun _ h => h.1 zero).trans_le (by positivity)
      have flat : (block₂ (word z)).1 = 0 := funext fun k =>
        (xPart_natAdd (parts.symm (0, Fin.append z 0)) k).symm.trans (congrFun (xPart_parts_symm _) _)
      have one := pr_mem_le (U := ⊥) (fun _ hu => (Submodule.mem_bot F).1 hu ▸ rfl) flat zero
      simp only [bot_sup_eq, Submodule.span_singleton_le_iff_mem, finrank_bot, bot_le, Law.pr_true, mul_one] at one
      refine (Law.pr_mono _ fun _ h => h.2).trans (one.trans ?_)
      rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, one_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    · rw [natCard_eq, finrank_fintype_fun_eq_card, Fintype.card_fin]
      exact bound (by omega)
  refine le_trans (Law.pr_mono_support _ fun T hT bad => by_contra fun good => bad fun t => ?_)
    ((Law.pr_or_le _ _ _).trans ((add_le_add inBlock noX).trans (by norm_num)))
  have mem {c : Word × F} : c ∈ move g id id (graph T t) ↔ _ :=
    (mem_move_isometries (a₁ := 1) (a₂ := 1)).trans mem_graph
  refine ⟨fun y => ?_, fun c hc block zero => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := exists_block (selfDual_matrixCode (mem_support_uniformMatrix.1 hT).1)
      (fun y hy => by_contra fun ne => good (.inl ⟨y, ne, hy⟩)) y
    refine ⟨(wordIsometry g 1 1 c, xPart c ⬝ᵥ t), mem.2 ?_, rfl⟩
    rw [QuadraticSpace.Orthogonal.inv_apply_self]
    exact ⟨hc, rfl⟩
  · have cut : Fin.append (zPart c.1 ∘ Fin.castAdd w) 0 = zPart c.1 := by
      funext i
      induction i using Fin.addCases with
      | left i => exact Fin.append_left ..
      | right k => rw [Fin.append_right, zPart_natAdd, block]; rfl
    have same : parts.symm (0, zPart c.1) = c.1 :=
      eq_of_parts ((xPart_parts_symm (0, zPart c.1)).trans zero.symm) (zPart_parts_symm (0, zPart c.1))
    have eq : word (zPart c.1 ∘ Fin.castAdd w) = (wordIsometry g 1 1)⁻¹ c.1 := by
      simp only [word]
      rw [cut, same]
    rw [← (wordIsometry g 1 1)⁻¹.apply_eq_zero, ← eq]
    exact by_contra fun ne => good (.inr ⟨_, ne, eq ▸ (mem.1 hc).1⟩)

/-! ## Encryption -/

theorem Spread.determined (h : Spread A A' C) (whole : Whole A A' S) (whole' : Whole A A' S') (card : #S = half)
    (card' : #S' = half) (apart : #(S ∩ S') + 500 ≤ half) : Determined (withPad C θ) S (withPad C θ) S' := by
  rintro ⟨⟨c, t⟩, c', t'⟩ hp zero zero'
  simp only [mem_pairs, mem_withPad] at hp
  obtain ⟨⟨hc, rfl⟩, ⟨hc', rfl⟩, hv, hv', block⟩ := hp
  obtain rfl : c = c' := sub_eq_zero.1 <| h.eq_zero_of_block
    ⟨⟨hc, mem_messageWords_of_zero zero⟩, _, whole.compl, card_compl_half card, hv⟩
    ⟨⟨hc', mem_messageWords_of_zero zero'⟩, _, whole'.compl, card_compl_half card', hv'⟩
    (sub_mem (Submodule.mem_sup_left (Submodule.mem_span_singleton_self c))
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self c'))) (sub_eq_zero.2 block)
  obtain rfl : c = 0 := by
    refine h.eq_zero (S := (S ∩ S')ᶜ) hc (mem_messageWords_of_zero zero)
      (fun i j a b => by simp [whole i j a b, whole' i j a b]) ?_ fun i hi => ?_
    · have : n = half + half := rfl
      rw [card_compl, Fintype.card_fin]
      omega
    · exact (em (i ∈ S)).elim (fun mem => hv' i (mem_compl.2 fun mem' => mem_compl.1 hi (mem_inter.2 ⟨mem, mem'⟩)))
        fun out => hv i (mem_compl.2 out)
  rw [map_zero]
  rfl

theorem Spread.regular (h : Spread A A' C) (hC : C.SelfDual) (card : #A = half) (card' : #A' = half)
    (apart : #(A ∩ A') + 500 ≤ half) (apart' : #(Aᶜ ∩ A'ᶜ) + 500 ≤ half) : Regular (withPad C θ) A (withPad C θ) A' :=
  have left := whole_left A A'
  have right : Whole A A' A' := fun _ _ _ h => h
  (regular_iff ⟨C, θ, hC, rfl⟩ ⟨C, θ, hC, rfl⟩ card card').2
    ⟨h.determined left.compl right.compl (card_compl_half card) (card_compl_half card') apart',
      h.determined left right card card' apart⟩

/-- Encryption does not abort if small subcodes have few zeros. -/
theorem regular_of_spread (hC : C.SelfDual) (balanced : Balanced J I) (h : Spread J I C) (h' : Spread J Jᶜ C) :
    Regular (withPad C θ) J (withPad C θ) I ∧ Regular (withPad C θ) J (withPad C θ) Jᶜ :=
  ⟨h.regular hC balanced.card_left balanced.card_right (inter_comm I J ▸ (balanced.card_quarter.2 0).2)
      (inter_comm Iᶜ Jᶜ ▸ (balanced.card_quarter.2 2).2),
    h'.regular hC balanced.card_left (card_compl_half balanced.card_left)
      (by simp [half_eq]) (by simp [half_eq, inter_comm])⟩

end EKEM
