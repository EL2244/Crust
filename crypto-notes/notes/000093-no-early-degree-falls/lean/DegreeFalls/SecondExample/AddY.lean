import DegreeFalls.SecondExample.OneBlock
import DegreeFalls.Transfer.Moore

/-!
# Adding a variable `y`

The rule behind Step 1 of Lemma 10.5, and behind the second line of the recursion (10.1). The new variable `y` enters
the forms of one block as `y (γ₁ x₁ + … + γₕ xₕ)`. The first `h` conjugates of this linear form are independent, so `y`
buys `h` more forms, provided that in the next lower degree the block can do without `x₁, …, xₕ`.
-/

namespace DegreeFalls.SecondExample
open Finset Λ Function

variable {K α β κ J : Type} [Field K]

/-- The Moore matrix is invertible, here acting on vectors modulo a subspace. -/
theorem mem_of_conjugates_mem [Algebra 𝔽₂ K] {ν E : Type} [Fintype ν] [AddCommGroup E] [Module K E] {γ : ν → K}
    (independent : LinearIndependent 𝔽₂ γ) {U : Submodule K E} {u : ℕ → E}
    (mem : ∀ x, ∑ e ∈ range (Fintype.card ν), γ x ^ 2 ^ e • u e ∈ U) {e : ℕ} (he : e < Fintype.card ν) : u e ∈ U := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U _).1 fun ℓ hℓ => ?_
  have moore := linearIndependent_conjugates (finrank_span_eq_card independent).ge
  refine Fintype.linearIndependent_iff.1 moore (fun e => ℓ (u e)) (funext fun x => ?_) ⟨e, he⟩
  simpa [sum_range, conjugate, mul_comm] using (U.mem_dualAnnihilator ℓ).1 hℓ _ (mem x)

/-- Modulo `I`, the variables `H` have no nonzero syzygy whose multipliers have their degrees in `T`. -/
def NoSyzygy {G : Type} [AddCommMonoid G] (w : α ⊕ κ × β → G) (T : Set G) (I : Ideal (Λ K (α ⊕ κ × β)))
    (H : Finset α) : Prop :=
  ∀ u : H → Λ K (α ⊕ κ × β), (∀ x, u x ∈ piece K w T) → ∑ x, u x * var (Sum.inl x.1) ∈ I → ∀ x, u x ∈ I

variable [DecidableEq α] [Fintype β]

theorem sequence_sub_mem {H X : Finset α} (sub : H ⊆ X) (g : α × β → K) (p : ℕ × κ) :
    sequence X g p - sequence (X \ H) g p ∈ idealOf (fun x : H => var (Sum.inl x.1)) univ := by
  rw [sequence, sequence, ← sum_sdiff sub, add_sub_cancel_left]
  refine sum_mem fun x hx => sum_mem fun y _ => Submodule.smul_of_tower_mem _ _ (Ideal.mul_mem_right _ _ ?_)
  exact mem_idealOf (f := fun x : H => (var (Sum.inl x.1) : Λ K (α ⊕ κ × β))) (i := ⟨x, hx⟩) (mem_univ _)

variable [CharP K 2] [DecidableEq β] [Fintype κ] [DecidableEq κ]

/-- Condition (c) for the conjugates of `y (γ₁ x₁ + … + γₕ xₕ)`: it is enough that `x₁, …, xₕ` have no syzygies. -/
theorem noOldSyzygy_of_variables [Algebra 𝔽₂ K] {G : Type} [AddCommMonoid G] {w : α ⊕ κ × β → G} {d : G} {T : Set G}
    {I : Ideal (Λ K (α ⊕ κ × β))} {N : Finset (α ⊕ κ × β)} (hI : IsOld N I) {y : β} (new : ∀ c, .inr (c, y) ∈ N)
    {H : Finset α} {γ : α → K} (independent : LinearIndependent 𝔽₂ γ) (no_syzygy : NoSyzygy w (shift T d) I H) :
    NoOldSyzygy w (fun _ => d) T N I (sequence H fun p => if p.2 = y then γ p.1 else 0) (members κ #H) := by
  rintro u hold deg syzygy ⟨e, c⟩ he
  -- Take the coefficient of the copy `c` of `y`.
  have coefficient (p : ℕ × κ) :
      pderiv (Sum.inr (c, y)) (u p * sequence H (fun p => if p.2 = y then γ p.1 else 0) p) =
        if c = p.2 then ∑ x : H, γ x ^ 2 ^ p.1 • u p * var (Sum.inl x.1) else 0 := by
    have form : u p * sequence H (fun p => if p.2 = y then γ p.1 else 0) p =
        var (Sum.inr (p.2, y)) * ∑ x : H, γ x ^ 2 ^ p.1 • u p * var (Sum.inl x.1) := by
      rw [sequence, ← sum_coe_sort H, mul_sum, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_eq_single_of_mem y (mem_univ y) fun y' _ ne => by simp [ne]]
      simp only [ite_true, Algebra.smul_def]
      ring
    rw [form, pderiv_mul, pderiv_var]
    simp [pderiv_var, pderiv_eq_zero (hold p) (new c)]
  have mem := hI _ (new c) _ syzygy
  simp only [map_sum, coefficient, sum_product, sum_ite_eq, mem_univ, ite_true] at mem
  rw [sum_comm] at mem
  simp only [← sum_mul] at mem
  have each := no_syzygy (fun x => ∑ e ∈ range #H, γ x ^ 2 ^ e • u (e, c))
    (fun x => sum_mem fun e _ => Submodule.smul_mem _ _ (deg (e, c))) mem
  rw [← Fintype.card_coe H] at each he
  exact mem_of_conjugates_mem (γ := fun x : H => γ x) (U := I.restrictScalars K) (u := fun e => u (e, c))
    (independent.comp _ Subtype.val_injective) each (mem_range.1 (mem_product.1 he).1)

variable [Fintype α] [Fintype J] [DecidableEq J] {Δ : Set (Finset (α ⊕ κ × β))} {σ : J → Block α} {j : J}
  {Y : Finset β} {b : ℕ}

/-- Suppose that the system is regular, one degree lower in `y`, if the block `j` does without its variables `H`. Then
the full forms of this block are regular in that degree too, and modulo them the variables `H` have no syzygies. -/
theorem RegularBlocks.with_variables {g : α × β → K} {H : Finset α}
    (lower : RegularBlocks Δ (b - 1) (update σ j ⟨(σ j).vars \ H, (σ j).length, (σ j).bound⟩) g univ)
    (separate : Separate σ) (linear : (σ j).bound ≤ 1) (sub : H ⊆ (σ j).vars)
    (unmarked : ∀ x ∈ H, Unrestricted Δ (.inl x)) :
    Regular (weight σ) (fun _ => formDegree j) (shift (bounds σ b) (0, 1)) (blocksIdeal Δ σ g (univ.erase j))
        (sequence (σ j).vars g) (members κ (σ j).length) ∧
      NoSyzygy (weight σ) (shift (bounds σ b) (formDegree j))
        (blocksIdeal Δ σ g (univ.erase j) ⊔ idealOf (sequence (σ j).vars g) (members κ (σ j).length)) H := by
  have hT := (isLowerSet_bounds σ b).shift (0, 1)
  have below : shift (bounds σ b) (0, 1) ⊆ bounds σ (b - 1) := fun d hd => ⟨hd.1, Nat.le_sub_one_of_lt hd.2⟩
  have graded {X} (hX : X ⊆ (σ j).vars) := separate.graded_block (Δ := Δ) (g := g) (g' := g) (A := univ.erase j) hX
  have graded_H {I : Ideal (Λ K (α ⊕ κ × β))} (hI : I.IsHomogeneous (forms K (weight σ))) :
      Graded (weight σ) (fun _ => (Pi.single j 1, 0)) I fun x : H => var (Sum.inl x.1) :=
    ⟨hI, fun x => by rw [← separate.weight_eq (κ := κ) (β := β) (sub x.2)]; exact var_mem_forms _ _, by simp⟩
  -- The variables `H` do not occur in the shorter forms, so they are regular modulo these.
  have free : IsOld (H.disjSum ∅)
      (blocksIdeal Δ σ g (univ.erase j) ⊔ idealOf (sequence ((σ j).vars \ H) g) (members κ (σ j).length)) :=
    (separate.isOld_others sub unmarked).sup
      (isOld_idealOf fun p _ => sequence_mem_old p fun x hx _ _ => by simp [(mem_sdiff.1 hx).2])
  obtain ⟨all, regular_H⟩ := regular_exchange (S := members κ (σ j).length) (graded Subset.rfl)
    (graded (sdiff_subset (t := H))) (graded_H (graded sub).ideal) hT
    ((lower.smaller_block separate sdiff_subset le_rfl fun _ _ _ => rfl).mono below)
    (free.regular_var hT (x := fun x : H => .inl x.1) (Sum.inl_injective.comp Subtype.val_injective)
      (fun x => inl_mem_disjSum.2 x.2) (graded_H ((graded sdiff_subset).sup_idealOf _).ideal) univ)
    fun p _ => sequence_sub_mem sub g p
  -- So the full forms are regular together with the variables `H`. In degree `1` these have no trivial syzygies either.
  refine ⟨all, fun u deg syzygy x => ?_⟩
  rw [show formDegree j = (Pi.single j 1, 0) + (0, 1) from rfl, ← shift_shift] at deg
  refine mem_of_no_room (graded_H ((graded Subset.rfl).sup_idealOf _).ideal) regular_H (fun d _ _ h => ?_)
    (fun x _ => deg x) syzygy x (mem_univ x)
  simpa using (h.1 j).trans linear

/-- **Adding an unmarked variable `y`,** by way of the unmarked variables `H` of a block `j` of degree `1`. -/
theorem HasExample.add_y [Algebra 𝔽₂ K] [IsAlgClosed K] (separate : Separate σ) (linear : (σ j).bound ≤ 1)
    {H : Finset α} (sub : H ⊆ (σ j).vars) (unmarked : ∀ x ∈ H, Unrestricted Δ (.inl x)) {y : β} (hy : y ∈ Y)
    (unmarked_y : ∀ c, Unrestricted Δ (.inr (c, y)))
    (fewer_forms : HasExample K Δ (Y.erase y) b (update σ j ⟨(σ j).vars, (σ j).length - #H, (σ j).bound⟩))
    (lower_degree : HasExample K Δ (Y.erase y) (b - 1) (update σ j ⟨(σ j).vars \ H, (σ j).length, (σ j).bound⟩)) :
    HasExample K Δ Y b σ := by
  obtain ⟨g, high, lower, support⟩ :=
    fewer_forms.common lower_degree (separate.shrink Subset.rfl) (separate.shrink sdiff_subset) #H (σ j).vars
  -- The new variables are the copies of `y`, and the new form is `y ∑ γₓ x` with independent coefficients.
  obtain ⟨γ, independent⟩ : ∃ γ : α → K, LinearIndependent 𝔽₂ γ :=
    have ⟨_, h⟩ := exists_independent K (Fintype.card α)
    ⟨_, h.comp _ (Fintype.equivFin α).injective⟩
  let N : Finset (α ⊕ κ × β) := univ.image fun c => .inr (c, y)
  have old_form (X : Finset α) (p : ℕ × κ) : sequence X g p ∈ old K N :=
    sequence_mem_old p fun x _ y' ne => by simpa [N] using fun e => ne (support x y' (by simp [e]))
  have setting : Deformable (weight σ) (fun _ => formDegree j) (blocksIdeal Δ σ g (univ.erase j)) N (0, 1)
      (sequence (σ j).vars g) (sequence H fun p => if p.2 = y then γ p.1 else 0) :=
    { graded := separate.graded_block Subset.rfl
      new_form := separate.sequence_mem_forms sub _
      new_degree := forall_mem_image.2 fun _ _ => rfl
      ne_zero := by simp
      le_degree := by simp [formDegree]
      old_ideal := (isOld_outside (forall_mem_image.2 fun c _ => unmarked_y c)).sup
        (isOld_idealOf fun _ _ => old_form _ _)
      old_form := old_form _
      linear := fun p => sequence_mem _ fun x _ y' ne => by
        rw [mul_comm, show y' = y from by_contra fun h => ne (ite_eq_right h)]
        exact var_mul_mem_linearIn (by simp [N]) (var_mem_old (by simp [N])) }
  -- The first system gives condition (a), and the second gives (b) and (c).
  obtain ⟨all, no_syzygy⟩ := lower.with_variables separate linear sub unmarked
  refine .of_deformation (g' := fun p => if p.2 = y then γ p.1 else 0) separate Subset.rfl sub
    (fun x y' h => ⟨support x y' fun mem => h (mem_of_mem_erase mem), ite_eq_right (ne_of_mem_of_not_mem hy h).symm⟩) linear
    setting high (setting.old_ideal.regular_mod setting.old_form all) ?_
  rw [Nat.log_one_right, add_zero]
  exact noOldSyzygy_of_variables (setting.old_ideal.sup (isOld_idealOf fun p _ => old_form _ p)) (by simp [N])
    independent no_syzygy

end DegreeFalls.SecondExample
