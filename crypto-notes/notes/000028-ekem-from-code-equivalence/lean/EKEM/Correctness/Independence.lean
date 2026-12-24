import EKEM.Correctness.Quadruple
import EKEM.Correctness.Zeros
import EKEM.Correctness.Halves

/-! # The four codewords are independent (Step 4 of Proposition 10.3)

Between them they have `n` zeros at the positions, and modulo `u` and `u'` they all vanish on the first block. That is
too many zeros for three dimensions. -/

noncomputable section
namespace EKEM
open Module Finset

variable {J I : Finset (Fin n)} {C U U' : Submodule F Word}

theorem whole_left (J I : Finset (Fin n)) : Whole J I J := fun _ _ h _ => h

theorem whole_quarter (j : Fin 4) : Whole J I (quarter J I j) := fun _ _ a b => by fin_cases j <;> simp [quarter, a, b]

theorem disjoint_quarter {j k : Fin 4} (ne : j ≠ k) : Disjoint (quarter J I j) (quarter J I k) := by
  have index (j) {i} : i ∈ quarter J I j → j = if i ∈ I then if i ∈ J then 0 else 1 else if i ∈ J then 3 else 2 := by
    fin_cases j <;> simp +contextual [quarter]
  exact disjoint_left.2 fun i hj hk => ne ((index j hj).trans (index k hk).symm)

/-- Opposite quarters have the same size, and none is close to a half. -/
theorem Balanced.card_quarter (h : Balanced J I) :
    ∑ j, #(quarter J I j) = n ∧ ∀ j, #(quarter J I (j + 2)) = #(quarter J I j) ∧ #(quarter J I j) + 500 ≤ half := by
  have split (A B : Finset (Fin n)) : #(A ∩ B) + #(A ∩ Bᶜ) = #A := by
    rw [← card_union_of_disjoint (disjoint_left.2 (by simp +contextual))]
    exact congrArg _ (by ext; simp only [mem_union, mem_inter, mem_compl]; tauto)
  have a := split I J
  have b := (split Iᶜ J).trans (card_compl_half h.card_right)
  have c := split J I
  rw [inter_comm J, inter_comm J] at c
  obtain ⟨_, _, _, _⟩ := h
  refine ⟨?_, fun j => ?_⟩
  · have : n = half + half := rfl
    simp [Fin.sum_univ_succ, quarter]
    omega
  · fin_cases j <;> simp [quarter] <;> omega

/-- No codeword is supported on one quarter. -/
theorem Spread.eq_zero_of_quarter (h : Spread J I C) (balanced : Balanced J I) {c : Word} (hc : c ∈ C)
    (message : c ∈ messageWords) (j : Fin 4) (zero : c ∈ vanishing (quarter J I j)ᶜ) : c = 0 := by
  refine h.eq_zero hc message (whole_quarter j).compl ?_ zero
  have := (balanced.card_quarter.2 j).2
  have : n = half + half := rfl
  rw [card_compl, Fintype.card_fin]
  omega

theorem zeroCount_add_quarters (le : U ≤ U') (Y : Finset (Fin 4)) {σ : Fin 4 → Fin 4} (inj : σ.Injective)
    (new : ∀ j ∈ Y, ∃ v ∈ U', v ∉ U ∧ v ∈ vanishing (quarter J I (σ j))) :
    zeroCount J I U + ∑ j ∈ Y, #(quarter J I (σ j)) ≤ zeroCount J I U' := by
  rw [← card_biUnion fun j _ k _ ne => disjoint_quarter (inj.ne ne)]
  refine zeroCount_add_le le fun i hi => ?_
  obtain ⟨j, hj, hi⟩ := mem_biUnion.1 hi
  obtain ⟨v, hv, out, zero⟩ := new j hj
  exact ⟨v, hv, out, vanishing_anti ((whole_quarter _).subset hi) zero⟩

theorem onHalf_of_mem {A : Finset (Fin n)} {u : Word} (hJ : #J = half) (hA : A = J ∨ A = Jᶜ) (h : u ∈ C ⊓ halfSpace A) :
    OnHalf J I C u := by
  refine ⟨⟨h.1, mem_messageWords_of_zero h.2.2⟩, A, ?_⟩
  rcases hA with rfl | rfl
  exacts [⟨whole_left _ _, hJ, h.2.1⟩, ⟨(whole_left _ _).compl, card_compl_half hJ, h.2.1⟩]

theorem Quadruple.independent {X K u u' v} (h : Quadruple C J I X K u u' v) (ne : K ≠ 0) (spread : Spread J I C)
    (balanced : Balanced J I) :
    finrank F ↥((F ∙ u) ⊔ F ∙ u') + 4 ≤ finrank F ↥((F ∙ u) ⊔ (F ∙ u') ⊔ .span F (Set.range v)) := by
  have hu : OnHalf J I C u := onHalf_of_mem balanced.card_left (ite_eq_or_eq ..) h.left
  have hu' : OnHalf J I C u' := onHalf_of_mem balanced.card_left (ite_eq_or_eq ..).symm h.right
  obtain ⟨le, small, start⟩ := hu.span_pair hu'
  have inj {c} := spread.eq_zero_of_block hu hu' (v := c)
  have flat : (F ∙ u) ⊔ (F ∙ u') ≤ LinearMap.ker secondBlock :=
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 h.left.2.2)
      ((Submodule.span_singleton_le_iff_mem _ _).2 h.right.2.2)
  have old : ∀ j : Fin 4, ![0, u, 0, u'] j ∈ (F ∙ u) ⊔ F ∙ u'
    | 0 | 2 => zero_mem _
    | 1 => Submodule.mem_sup_left (Submodule.mem_span_singleton_self u)
    | 3 => Submodule.mem_sup_right (Submodule.mem_span_singleton_self u')
  generalize (F ∙ u) ⊔ (F ∙ u') = L at *
  have first (j) : block₁ (v j) = block₁ (![0, u, 0, u'] j) := congrArg (·.1) (h.blocks j)
  have second (j) : block₂ (v j) = messageVector (if j ∈ X then K else 0) := congrArg (·.2) (h.blocks j)
  have least {W} (hL : L ≤ W) (hv : ∀ j, v j ∈ W) : L ⊔ .span F (Set.range v) ≤ W :=
    sup_le hL (Submodule.span_le.2 (Set.range_subset_iff.2 hv))
  have mem (j) : v j ∈ L ⊔ .span F (Set.range v) := Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩)
  have sub : L ≤ L ⊔ .span F (Set.range v) := le_sup_left
  generalize L ⊔ .span F (Set.range v) = U at *
  have shift : ∀ a b : Fin 4, a + 2 = b + 2 → a = b := by decide
  -- Add first the words of the quarters that are not exact, and then the others, whose second block is not zero.
  have inexact := zeroCount_add_quarters (J := J) (I := I) (le_inf sub flat) Xᶜ (σ := (· + 2)) (fun a b => shift a b)
    fun j hj => by
      have hj := mem_compl.1 hj
      refine ⟨v j, ⟨mem j, (second j).trans (by rw [ite_eq_right hj, messageVector_zero])⟩, fun hv => ?_,
        by simpa only [ite_eq_right hj] using h.zeros j⟩
      exact h.ne j hj (sub_eq_zero.1 (inj (L.sub_mem hv (old j)) (sub_eq_zero.2 (first j))))
  have exact := zeroCount_add_quarters (J := J) (I := I) (inf_le_left (a := U) (b := LinearMap.ker secondBlock)) X
    Function.injective_id fun j hj => by
      refine ⟨v j, mem j, fun hv => ne (messageVector_injective ?_), by simpa only [ite_eq_left hj, id] using h.zeros j⟩
      rw [messageVector_zero, ← show block₂ (v j) = 0 from hv.2, second, ite_eq_left hj]
  have total := (sum_add_sum_compl X _).trans balanced.card_quarter.1
  simp only [(balanced.card_quarter.2 _).1, id] at inexact exact
  have rank := U.finrank_map_add_finrank_inf_ker firstBlock
  have same : U ≤ (L.map firstBlock).comap firstBlock :=
    least (W := (L.map firstBlock).comap firstBlock) (fun c hc => ⟨c, hc, rfl⟩) fun j => ⟨_, old j, (first j).symm⟩
  have blocks := (Submodule.finrank_mono (Submodule.map_le_iff_le_comap.2 same)).trans (L.finrank_map_le firstBlock)
  have few := spread U (least (le.trans inf_le_left) h.mem)
    (least (le.trans inf_le_right) fun j => ⟨_, (second j).symm⟩)
  have many : half * finrank F L + n ≤ zeroCount J I U := by omega
  generalize finrank F ↥(U ⊓ LinearMap.ker firstBlock) = z, finrank F U = d, finrank F L = l at *
  rw [G_eq, κ_eq, half_eq] at few
  rw [n_eq, half_eq] at many
  omega

end EKEM
