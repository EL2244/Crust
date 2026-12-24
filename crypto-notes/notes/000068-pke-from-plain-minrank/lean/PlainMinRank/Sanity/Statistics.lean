import PlainMinRank.Attackers.Levels
import Shared.Algebra.Counting.RandomMatrix
import Shared.LinearAlgebra.GrowthTactic

/-!
# How far an instance is from uniform

With fewer than `n²` matrices an instance is statistically far from uniform, although no parity of its bits shows this. With more
than `n²` it is statistically close to uniform.
-/

namespace PlainMinRank.Sanity
open Complexity Cryptography Filter Matrix

theorem card_mat (m b : ℕ) : Fintype.card (Mat m b) = 2 ^ (b * m) := (Fintype.card_congr Matrix.of.symm).trans (by simp [pow_mul])

/-! ## Below `n²` matrices, hardness is a computational assumption -/

/-- With fewer than about `mb` matrices, the instances are a tiny fraction of all strings. So hardness is not statistical. -/
theorem instances_are_rare (m b K r : ℕ) :
    (unif _).pr (· ∈ (minRank m b K r).support) ≤ 2 ^ (K + (r * m + b * r)) / 2 ^ (b * m) := by
  rw [pr_unif_prod]
  refine Law.ex_le_const _ fun A => le_trans (Law.pr_mono _ fun Y h => ?_) ((Law.pr_exists_le_card_mul_const _
    (E := fun (x : Str K × Mat m r × Mat r b) Y => Y = codeword A x.1 + x.2.1 * x.2.2) fun _ => (pr_unif_eq _).le).trans_eq ?_)
  · simp [minRank] at h
    obtain ⟨s, L, R, rfl⟩ := h
    exact ⟨(s, L, R), rfl⟩
  · simp [card_mat, pow_add, div_eq_mul_inv]

/-- No parity of the bits of an instance has a bias above `2⁻ᴷ`. -/
theorem parities_are_unbiased (m b K r : ℕ) (φ : (Fin K → Mat m b) × Mat m b →+ F2) (nonzero : φ ≠ 0) :
    Close (1 / 2 ^ K) ((minRank m b K r).map φ) (unif F2) := by
  let restrict (s : Str K) : (Fin K → Mat m b) →+ F2 :=
    .mk' (fun A => φ (A, codeword A s)) fun A B => by rw [codeword_add_left, ← map_add]; rfl
  -- The parity ignores the public matrices for at most one secret.
  have unique (s s' : Str K) (h : restrict s = 0) (h' : restrict s' = 0) : s = s' := by
    by_contra ne
    obtain ⟨k, hk⟩ := Function.ne_iff.1 ne
    have zero {s} (h : restrict s = 0) (A) : φ (A, codeword A s) = 0 := DFunLike.congr_fun h A
    have last (Y : Mat m b) : φ (0, Y) = 0 := by
      have : ((0, Y) : (Fin K → Mat m b) × Mat m b) =
          (Pi.single k Y, codeword (Pi.single k Y) s) + (Pi.single k Y, codeword (Pi.single k Y) s') := by
        rw [Prod.mk_add_mk, ZModModule.add_self, ← codeword_add]
        simp [codeword, Pi.single_apply, F2.add_eq_one_iff.2 hk]
      rw [this, map_add, zero h, zero h', add_zero]
    refine nonzero (AddMonoidHom.ext fun (A, Y) => ?_)
    rw [show (A, Y) = (A, codeword A s) + (0, codeword A s + Y) by simp [add_add_cancel_left], map_add, zero h, last]
    rfl
  have rare : (unif (Str K)).pr (restrict · = 0) ≤ 1 / 2 ^ K := by
    by_cases h : ∃ s, restrict s = 0
    · exact (Law.pr_mono _ fun s hs => unique s _ hs h.choose_spec).trans ((pr_unif_eq _).le.trans (by simp))
    · exact (Law.pr_eq_zero _ (not_exists.1 h)).trans_le (by positivity)
  have h := Close.bind_of_bad (unif (Str K)) (bad := (restrict · = 0)) (ε := 0) (g := fun _ => unif F2)
    (f := fun s => (unif (Mat m r × Mat r b)).bind fun x => law fun A => restrict s A + φ (0, x.1 * x.2)) le_rfl fun s hs E => by
      obtain ⟨A, hA⟩ := DFunLike.ne_iff.1 hs
      have onto := law_of_surjective (restrict s) fun c =>
        (F2.eq_zero_or_one c).elim (fun h => ⟨0, by simp [h]⟩) fun h => ⟨A, h ▸ F2.eq_one_of_ne_zero hA⟩
      rw [Law.bind_congr _ fun x : Mat m r × Mat r b => (law_comp onto (· + φ (0, x.1 * x.2))).trans (law_add_right _)]
      simp
  rw [Law.bind_const, zero_add] at h
  convert h.mono rare using 1
  unfold minRank
  same_law A s L R
  exact Eq.trans (by simp) (map_add φ _ _)

/-! ## Above `n²` matrices, MinRank is hard outright -/

/-- Many public matrices almost always span the whole space, and then the noisy codeword is uniform. -/
theorem close_to_uniform {m b K : ℕ} (r k : ℕ) (many : m * b + k ≤ K) : Close (1 / 2 ^ k) (minRank m b K r) (unif _) := by
  have h := Close.bind_of_bad (unif (Fin K → Mat m b)) (bad := fun A => Submodule.span F2 (Set.range A) ≠ ⊤) (ε := 0)
    (f := fun A => (unif (Mat m r × Mat r b)).bind fun x => law fun s => (A, codeword A s + x.1 * x.2))
    (g := fun A => (unif (Mat m b)).map fun U => (A, U)) le_rfl fun A spans E => by
      have onto := law_of_surjective (.mk' (codeword A) (codeword_add A)) fun Y =>
        (Submodule.top_le_span_range_iff_forall_exists_fun F2).1 (not_not.1 spans).ge Y
      have each (x : Mat m r × Mat r b) : (law fun s => (A, codeword A s + x.1 * x.2)) = law fun U : Mat m b => (A, U) :=
        (law_comp onto fun U => (A, U + x.1 * x.2)).trans (law_comp (law_add_right (x.1 * x.2)) fun U => (A, U))
      simp only [each, Law.bind_const, unif_map, sub_self, abs_zero, le_refl]
  have rare := (pr_span_ne_top_le (K := F2) (V := Mat m b) (ι := Fin K)).trans (show _ ≤ (1 / 2 ^ k : ℝ) by
    rw [div_le_div_iff₀ (by simp) (by positivity), ← Nat.cast_pow, ← Module.card_eq_pow_finrank, card_mat, mul_comm b m]
    simpa [← pow_add] using pow_le_pow_right₀ (one_le_two (α := ℝ)) many)
  rw [← unif_prod, zero_add] at h
  convert h.mono rare using 1
  unfold minRank
  same_law

/-- **MinRank is hard without any assumption for `x > 2`.** So `Hard` can be met, by each kind of circuit and at each level. -/
theorem hard_with_many_matrices (𝒞 : Circuits) (level : Growth) {x : ℝ} (many : 2 < x) (y : ℝ) :
    Hard 𝒞 level (minRankAt x y) := by
  have sizes : ∀ᶠ n : ℕ in atTop, n * n + n ≤ power n x := by
    unfold power
    growth
  exact Level.imp (L := level.holds) (Level.of_le_inv_two_pow (.of_forall fun _ => le_rfl)) (monotonic_le _) <|
    sizes.mono fun n many _ _ small => (Circuits.Indist.of_close (close_to_uniform _ n many)).mono le_rfl small

end PlainMinRank.Sanity
