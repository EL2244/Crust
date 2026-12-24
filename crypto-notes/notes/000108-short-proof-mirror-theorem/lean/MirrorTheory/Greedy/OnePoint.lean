import MirrorTheory.Greedy.Influence
/-!
# The effect of one point (Lemma 4.2)

Run the process with and without an extra covered point. A set is drawn again only if it would have covered that point.
-/
noncomputable section
open Finset Matrix

namespace MirrorTheory
variable {Ω : Type} [DecidableEq Ω] {σ i j : ℕ} {ℓ ℓ' : Ω → ℝ} {f : Finset Ω → ℝ} {U B : Finset Ω}

/-- Definition 4.1. Among the sets of at most `σ` points, adding the point `x` changes `f` by at most `ℓ x`. -/
structure Lipschitz (σ : ℕ) (ℓ : Ω → ℝ) (f : Finset Ω → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ ℓ x
  add_point : ∀ U x, #U < σ → |f (insert x U) - f U| ≤ ℓ x

theorem Lipschitz.mono (h : Lipschitz σ ℓ f) (le : ∀ x, ℓ x ≤ ℓ' x) : Lipschitz σ ℓ' f :=
  ⟨fun x => (h.nonneg x).trans (le x), fun U x hU => (h.add_point U x hU).trans (le x)⟩

theorem Lipschitz.add_set (h : Lipschitz σ ℓ f) (room : #U + #B ≤ σ) : |f (U ∪ B) - f U| ≤ ∑ x ∈ B, ℓ x := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert x B hx ih =>
    rw [card_insert_of_notMem hx] at room
    rw [union_insert, sum_insert hx]
    exact (abs_sub_le _ (f (U ∪ B)) _).trans
      (add_le_add (h.add_point _ x ((card_union_le U B).trans_lt (by omega))) (ih (by omega)))

/-- To sample under a further condition `F`, keep the old sample if it satisfies `F`, and otherwise draw again. -/
theorem ex_cond_and {α : Type} (μ : Law α) {E F : α → Prop} [DecidablePred F] (h : 0 < μ.pr fun a => E a ∧ F a) (φ : α → ℝ) :
    (μ.cond fun a => E a ∧ F a).ex φ = (μ.cond E).ex fun a => if F a then φ a else (μ.cond fun a => E a ∧ F a).ex φ := by
  rw [← Law.cond_cond h]
  generalize μ.cond E = ν
  have kept := ν.pr_mul_ex_cond F φ
  generalize (ν.cond F).ex φ = c at kept ⊢
  rw [ν.ex_congr (ψ := fun a => (if F a then φ a else 0) + if F a then 0 else c) fun a => by split_ifs <;> simp,
    Law.ex_add, ← kept, Law.ex_ite]
  ring

namespace Greedy
variable [Fintype Ω] (P : Greedy Ω)

omit [Fintype Ω] in
theorem abs_union_draw_sub_le (h : Lipschitz (P.σ (j + 1)) ℓ f) (hj : j ≤ P.k) (hU : #U ≤ P.σ j)
    (hB : B ∈ (P.draw j U).support) : |f (U ∪ B) - f U| ≤ ∑ x ∈ B, ℓ x :=
  h.add_set (by rw [σ_succ, P.card_draw hj hB]; omega)

/-- One step changes a Lipschitz function little on average. -/
theorem abs_ex_draw_sub_le (h : Lipschitz (P.σ (j + 1)) ℓ f) (hj : j ≤ P.k) (hU : #U ≤ P.σ j) :
    |((P.draw j U).ex fun B => f (U ∪ B)) - f U| ≤ θ * (ℓ ⬝ᵥ P.u j) := calc
  _ = |(P.draw j U).ex fun B => f (U ∪ B) - f U| := by rw [Law.ex_sub, Law.ex_const]
  _ ≤ (P.draw j U).ex fun B => ∑ x ∈ B, ℓ x :=
    (Law.abs_ex_le _ _).trans (Law.ex_mono_support _ fun B => P.abs_union_draw_sub_le h hj hU)
  _ ≤ _ := P.ex_sum_mem j ℓ ▸ P.ex_draw_le hj hU fun B => sum_nonneg fun x _ => h.nonneg x

/-- Looking one step ahead multiplies the Lipschitz vector by `1 + L j`. -/
theorem lipschitz_step (h : Lipschitz (P.σ (j + 1)) ℓ f) (hj : j ≤ P.k) :
    Lipschitz (P.σ j) (ℓ ᵥ* (1 + P.L j)) fun U => (P.draw j U).ex fun B => f (U ∪ B) := by
  refine ⟨(LineSums.one.add (P.lineSums_L hj)).vecMul_nonneg h.nonneg, fun U x hU => ?_⟩
  have hU' : #(insert x U) ≤ P.σ j := (card_insert_le x U).trans hU
  have redrawn_near := P.abs_ex_draw_sub_le h hj hU'
  have coupling : ((P.draw j (insert x U)).ex fun B => f (insert x U ∪ B)) = (P.draw j U).ex fun B =>
      if x ∉ B then f (insert x U ∪ B) else (P.draw j (insert x U)).ex fun B => f (insert x U ∪ B) := by
    have pos := P.free_pos hj hU'
    simp only [draw, free, disjoint_insert_right, and_comm (a := x ∉ _)] at pos ⊢
    exact ex_cond_and _ pos _
  generalize ((P.draw j (insert x U)).ex fun B => f (insert x U ∪ B)) = redrawn at redrawn_near coupling ⊢
  -- If `B` is displaced, its other points are uncovered and the points of a new set are covered.
  let change (B : Finset Ω) : ℝ :=
    (if x ∈ B then ∑ y ∈ B.erase x, ℓ y else 0) + (if x ∈ B then 1 else 0) * (θ * (ℓ ⬝ᵥ P.u j))
  have change_nonneg (B : Finset Ω) : 0 ≤ change B :=
    add_nonneg (by split_ifs; exacts [sum_nonneg fun y _ => h.nonneg y, le_rfl])
      (mul_nonneg (by positivity) ((abs_nonneg _).trans redrawn_near))
  calc |redrawn - (P.draw j U).ex fun B => f (U ∪ B)| ≤ (P.draw j U).ex fun B => ℓ x + change B := by
        rw [coupling, ← Law.ex_sub]
        refine (Law.abs_ex_le _ _).trans (Law.ex_mono_support _ fun B hB => ?_)
        have size := P.card_draw hj hB
        have := P.σ_succ j
        by_cases hx : x ∈ B
        · have old := h.add_set (U := insert x U) (B := B.erase x) (by have := card_erase_le (s := B) (a := x); omega)
          rw [insert_union, ← union_insert, insert_erase hx, abs_sub_comm] at old
          simp only [change, hx, not_true, ite_true, ite_false]
          linarith [abs_sub_le redrawn (f (insert x U)) (f (U ∪ B)), h.nonneg x]
        · simpa [change, hx] using h.add_point (U ∪ B) x ((card_union_le U B).trans_lt (by omega))
    _ ≤ ℓ x + θ * (P.μ j).ex change := by
        rw [Law.ex_add, Law.ex_const]
        linarith [P.ex_draw_le hj hU.le change_nonneg]
    _ = (ℓ ᵥ* (1 + P.L j)) x := by
        simp only [change]
        rw [Law.ex_add, ex_sum_partners, Law.ex_mul_const, ← Law.pr_eq, ← u, vecMul_add, vecMul_one, Pi.add_apply]
        simp only [vecMul, dotProduct, mul_sum, ← sum_add_distrib, L, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          vecMulVec_apply, P.K_symm j x]
        exact congrArg _ (sum_congr rfl fun y _ => by ring)

/-- **Lemma 4.2.** Looking ahead from after step `j` to any later time multiplies the Lipschitz vector by at most `1 + Γ j`. -/
theorem lipschitz_run (h : Lipschitz (P.σ i) ℓ f) (hi : i ≤ P.k + 1) {j : ℕ} (hj : j < i) :
    Lipschitz (P.σ (j + 1)) (ℓ ᵥ* (1 + P.Γ j)) fun U => (P.run (j + 1) U i).ex f := by
  by_cases later : j + 1 < i
  · have product : 1 + P.Γ j = (1 + P.Γ (j + 1)) * (1 + P.L (j + 1)) := by
      rw [P.Γ_of_lt (j := j) (by omega), mul_add, mul_one]; abel
    simpa only [P.run_eq_bind later, Law.ex_bind, product, vecMul_vecMul] using
      P.lipschitz_step (lipschitz_run h hi later) (by omega)
  · obtain rfl : i = j + 1 := by omega
    simp only [run_self, Law.ex_pure, vecMul_add, vecMul_one]
    exact h.mono fun x => le_add_of_nonneg_right ((P.lineSums_Γ j).vecMul_nonneg h.nonneg x)
termination_by i - j

/-- The case of a constant Lipschitz vector. -/
theorem lipschitz_run_const {c : ℝ} (h : Lipschitz (P.σ i) (fun _ => c) f) (hi : i ≤ P.k) (hj : j < i) :
    Lipschitz (P.σ (j + 1)) (fun _ => c * 1.16) fun U => (P.run (j + 1) U i).ex f :=
  (P.lipschitz_run h (hi.trans P.k.le_succ) hj).mono fun x => (P.lineSums_one_add_Γ j).vecMul_le (h.nonneg x) (fun _ => le_rfl) x

omit [Fintype Ω] in
/-- One more covered point blocks few positions. -/
theorem lipschitz_free (hi : i ≤ P.k) : Lipschitz σ (fun _ => P.n i / P.N) (P.free i) := by
  refine ⟨fun _ => div_nonneg (Nat.cast_nonneg _) P.N_pos.le, fun U x _ => ?_⟩
  have fewer : P.free i (insert x U) ≤ P.free i U := Law.pr_mono _ fun B hB => (disjoint_insert_right.1 hB).2
  have most : P.free i U ≤ (P.μ i).pr (x ∈ ·) + P.free i (insert x U) :=
    Law.pr_le_add _ fun B hB => by rw [disjoint_insert_right]; tauto
  rw [abs_of_nonpos (by linarith)]
  linarith [P.point_le i hi x]

end Greedy
end MirrorTheory
