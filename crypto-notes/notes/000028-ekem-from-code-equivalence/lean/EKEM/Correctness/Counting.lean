import EKEM.Correctness.Independence
import EKEM.Correctness.Extension

/-! # The expected number of quadruples (Step 3 of Proposition 10.3)

The four codewords range over cosets of total dimension `3 * n = 4 * R - 172`. There are 16 sets of exact quarters,
`37 ^ 99` messages, and on average about `37 + 3` pairs `(u, u')`. -/

noncomputable section
namespace EKEM
open Module Finset

variable {J I A : Finset (Fin n)} {C W : Submodule F Word} {c : Word}

/-! ## The spaces over which the words range -/

/-- The words that vanish on `A` and on both blocks. -/
def positionSpace (A : Finset (Fin n)) : Submodule F Word := vanishing A ⊓ LinearMap.ker (.snd F _ _)

theorem positionSpace_le : positionSpace A ≤ halfSpace A := fun c h =>
  ⟨h.1, show c.2.2 = 0 from congrArg Prod.snd (show c.2 = 0 from h.2)⟩

theorem finrank_vanishing_inf {V : Type} [AddCommGroup V] [Module F V] [Module.Finite F V] (A : Finset (Fin n))
    (f : Block × Block →ₗ[F] V) (onto : Function.Surjective f) :
    #A + finrank F V + finrank F ↥(vanishing A ⊓ LinearMap.ker (f ∘ₗ .snd F _ _)) = 2 * R := by
  have count := ((entriesOn A).prod (f ∘ₗ .snd F _ _)).finrank_range_add_finrank_ker
  have kernel : LinearMap.ker ((entriesOn A).prod (f ∘ₗ .snd F _ _)) = vanishing A ⊓ LinearMap.ker (f ∘ₗ .snd F _ _) :=
    Submodule.ext fun _ => Prod.ext_iff.trans (and_congr_left' entriesOn_eq_zero)
  rwa [kernel, LinearMap.range_eq_top.2, finrank_top, finrank_word, finrank_prod, finrank_fintype_fun_eq_card,
    Fintype.card_coe] at count
  intro y
  obtain ⟨β, hβ⟩ := onto y.2
  obtain ⟨c, -, eq, rfl⟩ := exists_entriesOn A y.1 β
  exact ⟨c, Prod.ext eq hβ⟩

theorem finrank_positionSpace (A : Finset (Fin n)) : finrank F (positionSpace A) + #A = n := by
  have : #A + _ + finrank F (positionSpace A) = _ := finrank_vanishing_inf A .id Function.surjective_id
  rw [finrank_prod, finrank_block] at this
  have := G_eq; have := R_eq; have := n_eq
  omega

theorem finrank_halfSpace (hA : #A = half) : finrank F (halfSpace A) = R := by
  have : #A + _ + finrank F (halfSpace A) = _ := finrank_vanishing_inf A (.snd F _ _) Prod.snd_surjective
  rw [finrank_block] at this
  have := G_eq; have := R_eq; have := half_eq
  omega

theorem of_mem_ortho_positionSpace (h : c ∈ (positionSpace A).ortho) : c ∈ vanishing Aᶜ := fun i hi => by
  have := h (Pi.single i 1, 0) ⟨fun j hj => Pi.single_eq_of_ne (fun eq : j = i => mem_compl.1 hi (eq ▸ hj)) _, rfl⟩
  rw [form_word] at this
  simpa [blockDot, positions, block₁, block₂] using this

theorem of_mem_ortho_halfSpace (h : c ∈ (halfSpace A).ortho) : c ∈ vanishing Aᶜ ∧ block₁ c = 0 := by
  refine ⟨of_mem_ortho_positionSpace (Submodule.ortho_anti positionSpace_le h),
    QuadraticSpace.nondegenerate _ fun y => ?_⟩
  have := h (0, y, 0) ⟨fun _ _ => rfl, rfl⟩
  rwa [form_comm, form_prod, form_prod c.2, map_zero, map_zero, zero_add, add_zero] at this

theorem eq_zero_of_vanishing (h : c ∈ vanishing A) (h' : c ∈ vanishing Aᶜ) (blocks : c.2 = 0) : c = 0 :=
  Prod.ext (funext fun i => (em _).elim (h i) fun hi => h' i (mem_compl.2 hi)) blocks

theorem roomy_positionSpace (hA : #A ≤ half) : Roomy (positionSpace A) where
  nondegenerate := (Submodule.eq_bot_iff _).2 fun _ h =>
    eq_zero_of_vanishing h.1.1 (of_mem_ortho_positionSpace h.2) h.1.2
  le _ h := mem_messageWords_of_zero (positionSpace_le h).2
  large := by have := finrank_positionSpace A; have := n_eq; have := half_eq; omega

theorem roomy_halfSpace (hA : #A = half) : Roomy (halfSpace A) where
  nondegenerate := (Submodule.eq_bot_iff _).2 fun _ h =>
    eq_zero_of_vanishing h.1.1 (of_mem_ortho_halfSpace h.2).1 (Prod.ext (of_mem_ortho_halfSpace h.2).2 h.1.2)
  le _ h := mem_messageWords_of_zero h.2
  large := by have := finrank_halfSpace hA; have := R_eq; omega

theorem Spread.detects_halfSpace (h : Spread J I C) (hJ : #J = half) (hA : A = J ∨ A = Jᶜ) :
    Detects (halfSpace A) C := by
  intro c hc message ortho
  obtain ⟨zero, block⟩ := of_mem_ortho_halfSpace ortho
  have on : OnHalf J I C c := by
    refine ⟨⟨hc, message⟩, Aᶜ, ?_⟩
    rcases hA with rfl | rfl
    · exact ⟨(whole_left _ _).compl, card_compl_half hJ, zero⟩
    · exact ⟨(whole_left _ _).compl.compl, card_compl_half (card_compl_half hJ), zero⟩
  exact h.eq_zero_of_block on on (Submodule.mem_sup_left (Submodule.mem_span_singleton_self c)) block

/-! ## The count -/

theorem prod_expectedWords {S : Fin 4 → Finset (Fin n)} (total : ∑ j, #(S j) = n) :
    ∏ j, expectedWords (positionSpace (S j)) = 1.001 ^ 4 / 37 ^ 172 := by
  have dims := sum_congr (s₁ := univ) rfl fun j _ => finrank_positionSpace (S j)
  rw [sum_add_distrib, total, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at dims
  have spare : R * 4 = ∑ j, finrank F (positionSpace (S j)) + 172 := by have := R_eq; have := n_eq; omega
  simp only [expectedWords]
  rw [prod_div_distrib, prod_mul_distrib, prod_pow_eq_pow_sum, prod_const, prod_const, card_univ, Fintype.card_fin,
    ← pow_mul, spare, pow_add, mul_comm ((1.001 : ℝ) ^ 4), mul_div_mul_left _ _ (by positivity)]

theorem given_quadruple (balanced : Balanced J I) (X : Finset (Fin 4)) (K : Message) :
    Given ⊥ (fun C => Spread J I C ∧ ∃ u u' v, K ≠ 0 ∧ Quadruple C J I X K u u' v) (40.3 / 37 ^ 172) := by
  obtain ⟨total, sizes⟩ := balanced.card_quarter
  let S (j) := if j ∈ X then quarter J I j else quarter J I (j + 2)
  have card (j) : #(S j) = #(quarter J I j) := by simp only [S]; split_ifs; exacts [rfl, (sizes j).1]
  have isHalf {A} (hA : A = J ∨ A = Jᶜ) : #A = half := by
    rcases hA with rfl | rfl
    exacts [balanced.card_left, card_compl_half balanced.card_left]
  have left := ite_eq_or_eq (1 ∈ X) J Jᶜ
  have right := (ite_eq_or_eq (3 ∈ X) Jᶜ J).symm
  -- Choose `u`, then `u'`, and then the four codewords.
  have last (u u' : Word) (hU) (small) := prod_expectedWords (S := S) (by simp only [card, total]) ▸
    Given.many (U := ⊥ ⊔ (F ∙ u) ⊔ F ∙ u') (fun j => positionSpace (S j))
      (fun j => (0, block₁ (![0, u, 0, u'] j), messageVector (if j ∈ X then K else 0))) hU small
      (fun j => roomy_positionSpace (by have := (sizes j).2; rw [card]; omega)) fun j => ⟨_, rfl⟩
  have middle (u : Word) (hU) (small : finrank F ↥(⊥ ⊔ F ∙ u) ≤ 1) :=
    Given.any (U := ⊥ ⊔ F ∙ u) (fun _ => 1.001 ^ 4 / 37 ^ 172) hU (by omega) (roomy_halfSpace (isHalf right))
      (finrank_halfSpace (isHalf right)) (fun _ => by positivity) fun u' hU small => last u u' hU (by omega)
  refine (Given.any (U := ⊥) (fun d => 37 ^ d * (1.001 ^ 4 / 37 ^ 172) + 1.001 * (1.001 ^ 4 / 37 ^ 172)) bot_le
    (by simp) (roomy_halfSpace (isHalf left)) (finrank_halfSpace (isHalf left)) (fun _ => by positivity)
    fun u hU small => middle u hU (by rwa [finrank_bot] at small)).mono ?_ (by rw [finrank_bot]; norm_num)
  intro C ⟨spread, u, u', v, ne, h⟩
  refine ⟨spread.detects_halfSpace balanced.card_left left, u, h.left,
    spread.detects_halfSpace balanced.card_left right, u', h.right,
    v, fun j => ⟨fun c hc message ortho => ?_, h.mem j, sub_mem (h.zeros j) fun _ _ => rfl,
      sub_eq_zero.2 (h.blocks j)⟩, by rw [bot_sup_eq]; exact h.independent ne spread balanced⟩
  have zero := of_mem_ortho_positionSpace ortho
  simp only [S] at zero
  split_ifs at zero <;> exact spread.eq_zero_of_quarter balanced hc message _ zero

theorem pr_hasQuadruple (balanced : Balanced J I) :
    (uniformMatrix.pr fun T => Spread J I (matrixCode T) ∧ HasQuadruple J I (matrixCode T)) ≤ 16 * 40.3 / 37 ^ 73 := by
  have all := Given.union fun X => Given.union (given_quadruple balanced X)
  have sets : Nat.card (Finset (Fin 4)) = 16 := by simp
  have messages : Nat.card Message = 37 ^ 99 := by rw [natCard_eq, finrank_fintype_fun_eq_card, Fintype.card_fin, κ_eq]
  simp only [Given, bot_le, true_and, Law.pr_true, sets, messages] at all
  exact (Law.pr_mono _ fun T ⟨spread, X, K, h⟩ => ⟨X, K, spread, h⟩).trans (all.trans (by norm_num))

end EKEM
