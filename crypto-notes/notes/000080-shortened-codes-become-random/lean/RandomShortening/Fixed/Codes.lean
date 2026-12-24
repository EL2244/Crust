import Shared.Probability.Fourier.CharacterSums
import Shared.Probability.Fourier.ComplexMean
import RandomShortening.Bias.Balanced
import RandomShortening.Fixed.Descent

/-!
# From codes and characters to distributions of rows (Section 4)

The proof sees a code only as the distribution of a random row. This file translates the hypotheses and the minor.
-/

noncomputable section

namespace RandomShortening

open Complexity Finset Matrix Module Submodule

variable {F ι : Type} [Field F] {k₀ n b : ℕ} {β : ℝ}

theorem vanishingOn_code (A : Matrix ι (Fin k₀) F) (pool : Fin b → ι) :
    (code A).vanishingOn (Set.range pool) = (LinearMap.ker (Matrix.of fun i => A (pool i)).mulVecLin).map A.mulVecLin := by
  ext c
  constructor
  · rintro ⟨⟨x, rfl⟩, zero⟩
    exact ⟨x, funext fun i => zero _ ⟨i, rfl⟩, rfl⟩
  · rintro ⟨x, zero, rfl⟩
    exact ⟨⟨x, rfl⟩, Set.forall_mem_range.2 (congrFun zero)⟩

theorem minor_code (A : Matrix ι (Fin k₀) F) (J : Fin n → ι) (pool : Fin b → ι) :
    minor (code A) J pool = minorOfRows (fun j => A (J j)) fun i => A (pool i) := by
  rw [minor, vanishingOn_code, LinearCode.restrict, ← Submodule.map_comp]
  rfl

/-- The words whose messages are orthogonal to `U`, read at `J`, are the minor for a pool with span `U`. -/
theorem restrict_subcode (A : Matrix ι (Fin k₀) F) (J : Fin n → ι) (U : Submodule F (Fin k₀ → F)) :
    LinearCode.restrict (U.perp.map A.mulVecLin) J = minorOfSpan (fun j => A (J j)) U := by
  rw [minorOfSpan_eq, LinearCode.restrict, ← Submodule.map_comp]
  rfl

/-- A codeword's bias is an average of the means of nontrivial characters. -/
theorem smallBias_of_characters [Finite F] {V : Type} [AddCommGroup V] [Module F V] {P P₀ : Law V}
    (characters : ∀ χ : AddChar V ℂ, χ ≠ 1 → ‖P.charFun χ‖ ≤ β) (dense : ∀ v, P₀.mass v ≤ P.mass v / (1 - 1 / 64)) :
    SmallBias F β P₀ := by
  classical
  have := Fintype.ofFinite F
  refine ⟨P, fun c hc => ?_, fun v => (dense v).trans_eq (by ring)⟩
  obtain ⟨ψ, primitive⟩ := AddChar.exists_isPrimitive F
  let χ (t : F) : AddChar V ℂ := (ψ.mulShift t).compAddMonoidHom c.toAddMonoidHom
  have nontrivial {t : F} (ht : t ≠ 0) : χ t ≠ 1 := fun h => primitive ht <| AddChar.ext _ _ fun x => by
    obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 hc
    have : ψ (t * c ((x / c v) • v)) = 1 := DFunLike.congr_fun h _
    rwa [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv] at this
  have total : ∑ t, P.charFun (χ t) = (Nat.card F * P.pr (c · = 0) : ℝ) := by
    rw [Law.pr_eq, ← Law.ex_const_mul, ← Law.cex_ofReal]
    refine (P.cex_sum ..).symm.trans (congrArg P.cex (funext fun v => (AddChar.sum_mulShift (c v) primitive).trans ?_))
    split_ifs <;> simp
  have trivial : P.charFun (χ 0) = 1 := by
    rw [AddChar.ext (χ 0) 1 fun v => show ψ (0 * c v) = 1 by simp]
    exact P.cex_const 1
  have bound : |Nat.card F * P.pr (c · = 0) - 1| ≤ ∑ _t ∈ univ.erase (0 : F), β := by
    refine le_of_eq_of_le ?_ ((norm_sum_le _ fun t => P.charFun (χ t)).trans
      (sum_le_sum fun t ht => characters _ (nontrivial (ne_of_mem_erase ht))))
    rw [sum_erase_eq_sub (mem_univ 0), total, trivial, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]
    rfl
  have pos : (0 : ℝ) < Nat.card F - 1 := sub_pos.2 (by simpa using Fintype.one_lt_card (α := F))
  rw [bias, abs_div, abs_of_pos pos, div_le_iff₀' pos]
  exact bound.trans_eq (by rw [sum_erase_eq_sub (mem_univ 0)]; simp [sub_mul])

variable [Fintype ι] [Nonempty ι]

/-- The row at a uniform position that is not forbidden. -/
def allowedRow (A : Matrix ι (Fin k₀) F) (forbidden : Finset ι) : Law (Fin k₀ → F) :=
  ((unif ι).cond (· ∉ forbidden)).map fun i => A i

theorem randomMinor_code (A : Matrix ι (Fin k₀) F) (J : Fin n → ι) (forbidden : Finset ι) :
    randomMinor (code A) J forbidden b = ((allowedRow A forbidden).iid (Fin b)).map (minorOfRows fun j => A (J j)) := by
  rw [allowedRow, Law.iid, Law.pi_map]
  exact Law.map_congr _ (minor_code A J)

/-- Shortening at a position changes the code exactly if the row there is fresh. -/
theorem shortenBy_code (A : Matrix ι (Fin k₀) F) (forbidden : Finset ι) (b : ℕ) :
    shortenBy (code A) forbidden b = (freshSpan F (allowedRow A forbidden) b).map fun U => U.perp.map A.mulVecLin := by
  have fresh (U : Submodule F (Fin k₀ → F)) (i : ι) : (∃ c ∈ U.perp.map A.mulVecLin, c i ≠ 0) ↔ A i ∉ U := by
    conv_rhs => rw [← U.perp_perp, mem_perp]
    simp [mulVec, dotProduct_comm]
  have shorten (U : Submodule F (Fin k₀ → F)) (i : ι) :
      LinearCode.vanishingOn (U.perp.map A.mulVecLin) {i} = (U ⊔ span F {A i}).perp.map A.mulVecLin := by
    ext c
    simp only [perp_sup, Submodule.mem_map, Submodule.mem_inf, mem_perp_span, Set.mem_singleton_iff, forall_eq]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, zero⟩
      exact ⟨x, ⟨hx, zero i rfl⟩, rfl⟩
    · rintro ⟨x, ⟨hx, zero⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, forall_eq.2 zero⟩
  induction b with
  | zero => simp [shortenBy, freshSpan, code]
  | succ b ih =>
    rw [shortenBy, ih, freshSpan, Law.bind_map, Law.bind_eq, Law.map_bind]
    simp only [fresh, shorten, addFresh, allowedRow, Law.cond_map]
    rfl

theorem smallBias_allowedRow [Finite F] {A : Matrix ι (Fin k₀) F} {forbidden : Finset ι}
    (zeros : ∀ x ≠ 0, |(unif ι).pr (fun i => (A *ᵥ x) i = 0) - 1 / Nat.card F| ≤ β / 2)
    (few : 64 * #forbidden ≤ Fintype.card ι) : SmallBias F β (allowedRow A forbidden) := by
  refine ⟨(unif ι).map fun i => A i, fun c hc => ?_, fun v => ?_⟩
  · obtain ⟨x, hx⟩ := c.exists_eq_dotProduct
    have near := zeros x fun zero => hc (LinearMap.ext fun v => by simp [hx, zero])
    have two_le : (2 : ℝ) ≤ Nat.card F := by exact_mod_cast Finite.one_lt_card (α := F)
    rw [bias, show ((unif ι).map fun i => A i).pr (c · = 0) = (unif ι).pr fun i => (A *ᵥ x) i = 0 from
      (unif ι).pr_congr fun i => (hx (A i)).congr_left]
    generalize (Nat.card F : ℝ) = q at near two_le
    generalize (unif ι).pr _ = z at near
    have pos : 0 < q - 1 := by linarith
    rw [show q * z - 1 = (z - 1 / q) * q by field_simp, abs_div, abs_mul, abs_of_pos pos, abs_of_pos (a := q) (by linarith),
      div_le_iff₀ pos]
    exact (mul_le_mul near (by linarith : q ≤ 2 * (q - 1)) (by linarith) ((abs_nonneg _).trans near)).trans_eq (by ring)
  · have most : 63 / 64 ≤ (unif ι).pr (· ∉ forbidden) := by
      have few : (64 * #forbidden : ℝ) ≤ Fintype.card ι := by exact_mod_cast few
      rw [Law.pr_not, pr_unif_mem, le_sub_comm, div_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos)]
      linarith
    calc _ ≤ (unif ι).pr (A · = v) / (unif ι).pr (· ∉ forbidden) := Law.pr_cond_le (by linarith) _
      _ ≤ (unif ι).pr (A · = v) / (63 / 64) := div_le_div_of_nonneg_left (Law.pr_nonneg ..) (by norm_num) most
      _ = 64 / 63 * (unif ι).pr (A · = v) := by ring

/-- In a binary code of small bias, every nonzero codeword vanishes at about half of the positions. -/
theorem BiasAtMost.fraction_of_zeros {A : Matrix ι (Fin k₀) F2} (h : BiasAtMost A β) (x : Fin k₀ → F2) (hx : x ≠ 0) :
    |(unif ι).pr (fun i => (A *ᵥ x) i = 0) - 1 / 2| ≤ β / 2 := by
  have near : |2 * (unif ι).pr (fun i => (A *ᵥ x) i = 0) - 1| ≤ β := biasAtMost_iff_pr.1 h x hx
  rw [abs_le] at near ⊢
  constructor <;> linarith [near.1, near.2]

end RandomShortening
