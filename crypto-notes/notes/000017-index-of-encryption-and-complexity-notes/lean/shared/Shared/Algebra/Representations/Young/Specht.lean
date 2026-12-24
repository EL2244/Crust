import Shared.Algebra.Representations.Plancherel
import Shared.Algebra.Representations.Young.JucysMurphy
import Shared.Algebra.Representations.Young.SumOfSquares

/-! # The Specht modules are the irreducible representations of the symmetric group

An intertwiner commutes with the Jucys-Murphy elements, whose eigenvalues tell the tableaux apart, so it is diagonal.
Its diagonal is constant because exchanges of consecutive entries connect the tableaux of a shape. The squared dimensions
add up to `n!`, so there are no other irreducible representations. -/

noncomputable section

open Finset Matrix Equiv StandardTableau

variable {n : ℕ} {μ ν : YoungDiagram}

/-- Exchanges of consecutive entries lead from any tableau to any other of the same shape. -/
theorem StandardTableau.swap_induction {P : StandardTableau n → Prop} {S : StandardTableau n} (hS : P S)
    (step : ∀ (T : StandardTableau n) i j h hT, P (T.swap i j h hT) → P T) (T : StandardTableau n)
    (hT : T.shape = S.shape) : P T := by
  choose π hπ using fun a => mem_shape.1 (hT ▸ T.cell_mem_shape a)
  clear hT
  induction hk : ∑ a : Fin n, (n - a) * (π a).val using Nat.strong_induction_on generalizing T π with | _ k ih => ?_
  by_cases hd : ∃ i j : Fin n, i.val + 1 = j ∧ π j < π i
  · obtain ⟨i, j, h, hlt⟩ := hd
    refine step T i j h (fun hle => hlt.not_ge (S.le_of_cell_le (by rwa [hπ, hπ])))
      (ih _ ?_ _ (π ∘ Equiv.swap i j) (fun a => hπ _) rfl)
    have : ∑ a : Fin n, ((n - Equiv.swap i j a) + if a = i then 1 else 0) * (π a).val =
        ∑ a : Fin n, ((n - a) + if a = j then 1 else 0) * (π a).val :=
      sum_congr rfl fun a _ => congrArg (· * _) (by rw [swap_apply_def]; split_ifs <;> omega)
    simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, one_mul, sum_ite_eq', mem_univ, ite_true] at this
    rw [← Equiv.sum_comp (Equiv.swap i j)]
    simp only [Function.comp_apply, swap_apply_self]
    omega
  · have hmono (d : ℕ) (a b : Fin n) (h : a.val + d = b) : (π a).val + d ≤ π b := by
      induction d generalizing b with
      | zero => rw [Fin.ext h]; exact le_rfl
      | succ d ih =>
        obtain ⟨c, hc⟩ : ∃ c : Fin n, c.val + 1 = b := ⟨⟨a + d, by omega⟩, h⟩
        have := ih c (by omega)
        have : ¬π b < π c := fun h => hd ⟨c, b, hc, h⟩
        have : π c ≠ π b := fun e => by have := T.injective ((hπ c).symm.trans (e ▸ hπ b)); omega
        omega
    have hid (a : Fin n) : π a = a := by
      have := hmono a ⟨0, a.pos⟩ a (zero_add _)
      have := hmono (n - 1 - a) a ⟨n - 1, by omega⟩ (by dsimp only; omega)
      omega
    rwa [← StandardTableau.ext (x := S) (y := T) (funext fun a => by rw [← hπ, hid])]

namespace UnitaryRep

open Young

theorem eq_of_mem_intertwiners_specht {A} (hA : A ∈ intertwiners (specht n ν) (specht n μ)) {T S} (h : A T S ≠ 0) :
    T.1 = S.1 := content_injective <| funext fun j => by
  have := congrFun₂ (jucysMurphy_mul_of_mem_intertwiners hA j) T S
  rw [specht_jucysMurphy, specht_jucysMurphy, diagonal_mul, mul_diagonal, mul_comm] at this
  exact Int.cast_injective (mul_left_cancel₀ h this)

theorem isIrreducible_specht (hμ : μ.card = n) : (specht n μ).IsIrreducible := by
  obtain ⟨S, hS⟩ := exists_shape_eq hμ
  have : Nonempty (OfShape n μ) := ⟨S, hS⟩
  refine isIrreducible_of_forall_eq_smul_one fun A hA => ?_
  obtain ⟨a, rfl⟩ : ∃ a, A = diagonal a := ⟨A.diag, Matrix.ext fun T U => by
    by_cases h : T = U
    · simp [h]
    · exact (not_not.1 fun h0 => h (Subtype.ext (eq_of_mem_intertwiners_specht hA h0))).trans
        (diagonal_apply_ne _ h).symm⟩
  refine ⟨a ⟨S, hS⟩, (congrArg _ (funext fun T => ?_)).trans (smul_one_eq_diagonal _).symm⟩
  refine swap_induction (P := fun T => ∀ hT, a ⟨T, hT⟩ = a ⟨S, hS⟩) (fun _ => rfl) (fun T i j h hT ih hμ => ?_) T.1
    (T.2.trans hS.symm) T.2
  have hμ' := (T.shape_swap h hT).trans hμ
  have hne : T.swap i j h hT ≠ T := fun e => hT (by simpa using (congrArg (·.cell i) e).ge)
  have := congrFun₂ (hA (Equiv.swap i j)) ⟨T, hμ⟩ ⟨_, hμ'⟩
  rw [diagonal_mul, mul_diagonal, mul_comm] at this
  refine (mul_right_cancel₀ ?_ this).symm.trans (ih hμ')
  rw [specht_apply, young_swap h, swapMatrix, of_apply, ite_eq_right hne, ite_eq_left (T.content_swap h hT), zero_add]
  exact mt (move_eq_zero_iff.trans (T.cell_le_cell_iff h).symm).1 hT

theorem eq_of_equivalent_specht (hμ : μ.card = n) (h : (specht n μ).Equivalent (specht n ν)) : μ = ν := by
  obtain ⟨U, hU, hiso, -⟩ := h
  have := (isIrreducible_specht hμ).nonempty
  by_contra hne
  obtain rfl : U = 0 := Matrix.ext fun T S => not_not.1 fun h0 =>
    hne (S.2.symm.trans (eq_of_mem_intertwiners_specht hU h0 ▸ T.2))
  simp at hiso

/-- **The irreducible representations of the symmetric group** are the Specht modules of the partitions of `n`. -/
theorem isCompleteFamily_specht (n : ℕ) : IsCompleteFamily fun μ : YoungDiagram.ofCard n => specht n μ := by
  refine isCompleteFamily_of_sum_card_sq (fun μ => isIrreducible_specht (YoungDiagram.mem_ofCard.1 μ.2))
    (fun μ ν h => Subtype.ext (eq_of_equivalent_specht (YoungDiagram.mem_ofCard.1 μ.2) h)) ?_
  rw [Fintype.card_perm, Fintype.card_fin, ← YoungDiagram.sum_numTableaux_sq, ← sum_coe_sort (YoungDiagram.ofCard n)]
  exact sum_congr rfl fun μ _ => by rw [card_ofShape (YoungDiagram.mem_ofCard.1 μ.2)]

variable {α m : Type*} [Fintype α] [DecidableEq α] [Fintype m] [DecidableEq m]

theorem IsIrreducible.exists_specht {ρ : UnitaryRep (Perm (Fin n)) m} (h : ρ.IsIrreducible) :
    ∃ μ : YoungDiagram, μ.card = n ∧ (specht n μ).Equivalent ρ :=
  let ⟨μ, hμ⟩ := (isCompleteFamily_specht n).exists_equivalent h
  ⟨μ, YoungDiagram.mem_ofCard.1 μ.2, hμ⟩

theorem multiplicity_specht_specht (hμ : μ.card = n) (hν : ν.card = n) :
    multiplicity (specht n μ) (specht n ν) = if μ = ν then 1 else 0 := by
  split_ifs with h
  · subst h
    exact (isIrreducible_specht hμ).multiplicity_self
  · exact (isIrreducible_specht hμ).multiplicity_eq_zero (isIrreducible_specht hν) (mt (eq_of_equivalent_specht hμ) h)

/-! ## Sums over partitions -/

section Sums

open YoungDiagram

variable (ρ : UnitaryRep (Perm (Fin n)) m) (f : Perm (Fin n) → ℂ) (g : Perm (Fin n))

theorem character_eq_sum_specht :
    ρ.character g = ∑ μ ∈ ofCard n, multiplicity (specht n μ) ρ * (specht n μ).character g := by
  rw [(isCompleteFamily_specht n).character_eq_sum, ← sum_coe_sort (ofCard n)]

theorem trace_fourier_eq_sum_specht :
    (ρ.fourier f).trace = ∑ μ ∈ ofCard n, multiplicity (specht n μ) ρ * ((specht n μ).fourier f).trace := by
  rw [(isCompleteFamily_specht n).trace_fourier_eq_sum, ← sum_coe_sort (ofCard n)]

theorem sum_norm_sq_fourier_eq_sum_specht : ∑ a, ∑ b, ‖ρ.fourier f a b‖ ^ 2 =
    ∑ μ ∈ ofCard n, multiplicity (specht n μ) ρ * ∑ T, ∑ S, ‖(specht n μ).fourier f T S‖ ^ 2 := by
  rw [(isCompleteFamily_specht n).sum_norm_sq_fourier_eq_sum, ← sum_coe_sort (ofCard n)]

theorem fourier_inversion_specht :
    ∑ μ ∈ ofCard n, μ.numTableaux * ((specht n μ).fourier f * specht n μ g⁻¹).trace = n.factorial * f g := by
  have := (isCompleteFamily_specht n).fourier_inversion f g
  rw [Fintype.card_perm, Fintype.card_fin] at this
  rw [← this, ← sum_coe_sort (ofCard n)]
  exact sum_congr rfl fun μ _ => by rw [card_ofShape (mem_ofCard.1 μ.2)]

theorem plancherel_specht : ∑ μ ∈ ofCard n, μ.numTableaux * ∑ T, ∑ S, ‖(specht n μ).fourier f T S‖ ^ 2 =
    n.factorial * ∑ g, ‖f g‖ ^ 2 := by
  have := (isCompleteFamily_specht n).plancherel f
  rw [Fintype.card_perm, Fintype.card_fin] at this
  rw [← this, ← sum_coe_sort (ofCard n)]
  exact sum_congr rfl fun μ _ => by rw [card_ofShape (mem_ofCard.1 μ.2)]

/-- The characters of the symmetric group are real. -/
theorem star_character_perm : star (ρ.character g) = ρ.character g := by
  rw [character_eq_sum_specht]
  simp only [character, trace, diag_apply, specht_apply, star_sum, star_mul', star_natCast, star_young_apply]

end Sums

/-! ## Multiplying by the sign -/

/-- The product of a representation with the sign. -/
def signTwist (ρ : UnitaryRep (Perm α) m) : UnitaryRep (Perm α) m where
  toFun g := ((Perm.sign g : ℤ) : ℂ) • ρ g
  map_one' := by simp
  map_mul' g h := by simp [smul_smul, mul_comm]
  map_inv' g := by simp [apply_inv]

theorem signTwist_apply (ρ : UnitaryRep (Perm α) m) (g : Perm α) : ρ.signTwist g = ((Perm.sign g : ℤ) : ℂ) • ρ g := rfl

@[simp] theorem character_signTwist (ρ : UnitaryRep (Perm α) m) (g : Perm α) :
    ρ.signTwist.character g = (Perm.sign g : ℤ) * ρ.character g := trace_smul _ _

theorem IsIrreducible.signTwist {ρ : UnitaryRep (Perm α) m} (h : ρ.IsIrreducible) : ρ.signTwist.IsIrreducible :=
  ⟨h.nonempty, fun W hW => h.eq_bot_or_eq_top W fun g v hv => by
    have := W.smul_mem ((Perm.sign g : ℤ) : ℂ)⁻¹ (hW g v hv)
    rwa [signTwist_apply, smul_mulVec, inv_smul_smul₀ (by simp)] at this⟩

/-- The conjugate partition gives the product with the sign. -/
theorem equivalent_specht_transpose (hμ : μ.card = n) : (specht n μ.transpose).Equivalent (specht n μ).signTwist := by
  obtain ⟨ν, hν, h⟩ := (isIrreducible_specht hμ).signTwist.exists_specht
  suffices ν = μ.transpose by subst this; exact h
  obtain ⟨U, hU, hiso, -⟩ := h
  have := (isIrreducible_specht hν).nonempty
  have hneg (j) : (specht n μ).signTwist.jucysMurphy j = -(specht n μ).jucysMurphy j := by
    rw [jucysMurphy, jucysMurphy, ← sum_neg_distrib]
    exact sum_congr rfl fun i hi => by simp [signTwist_apply, (mem_filter.1 hi).2.ne]
  by_contra hne
  obtain rfl : U = 0 := Matrix.ext fun T S => not_not.1 fun h0 => by
    have : T.1.transpose = S.1 := content_injective <| funext fun j => by
      have := congrFun₂ (jucysMurphy_mul_of_mem_intertwiners hU j) T S
      rw [hneg, specht_jucysMurphy, specht_jucysMurphy, diagonal_neg, diagonal_mul, mul_diagonal, mul_comm] at this
      rw [content_transpose]
      exact_mod_cast mul_left_cancel₀ h0 this
    exact hne (S.2.symm.trans (by rw [← this, shape_transpose, T.2]))
  simp at hiso

theorem character_specht_transpose (hμ : μ.card = n) (g : Perm (Fin n)) :
    (specht n μ.transpose).character g = (Perm.sign g : ℤ) * (specht n μ).character g := by
  rw [(equivalent_specht_transpose hμ).character_eq, character_signTwist]

end UnitaryRep
