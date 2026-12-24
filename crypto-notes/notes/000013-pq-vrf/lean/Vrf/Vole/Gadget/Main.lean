import Vrf.Vole.Gadget.Proof.Words
/-! # The tables behind residue masks are exact -/
namespace Vrf.Vole.Crt
open Polynomial Vrf.Math

theorem atPlaces_exact : AtPlaces := fun _ _ _ _ h1 h2 h3 h4 h5 h6 => general _ _ _ _ _ _ _
  ⟨h1, places_good, h2, fun i k _ => h3 i k, fun k l d hk hl => isCoprime_of_coprime (k := 40) (by revert k l; decide +kernel),
    by decide +kernel, by simpa using h4, fun k => le_trans (by revert k; decide +kernel) h5, h6,
    by rw [show ∑ k, (places k).deg = 127 by decide +kernel, h4, add_comm]⟩
/-- Other depths need one computation. -/
theorem exact_ofDepths {τ : ℕ} {d : Fin τ → ℕ} (h : fits d fun i => (moduli (List.ofFn d)).getD i 0) : (ofDepths d).Exact :=
  general _ _ _ _ _ _ _ (fit_of_fits h)
theorem fits_sets : ∀ s ∈ sets, fits (depth s.1 s.2) (fun i => (moduli (List.ofFn (depth s.1 s.2))).getD i 0) ∧
    ∑ i, depth s.1 s.2 i = s.2 := by
  repeat' refine List.forall_mem_cons.2 ⟨by decide +kernel, ?_⟩
  nofun
theorem card_products : Nat.card (Σ k, (places k).Form) = 312 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]; simp only [Fintype.card_fin]; decide +kernel
theorem exact_sets : Sets := fun s hs => by
  obtain ⟨h, e⟩ := fits_sets s hs
  refine ⟨exact_ofDepths h, card_products, ?_, by simp [e]⟩
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, ← e]
  congr 1
  convert (fit_of_fits h).card_lead
theorem exact_9_112 : (even 9 112).Exact := (exact_sets (9, 112) (by decide)).1
theorem exact_14_117 : (even 14 117).Exact := (exact_sets (14, 117) (by decide)).1
theorem exact_7_109 : (even 7 109).Exact := (exact_sets (7, 109) (by decide)).1
theorem exact_8_110 : (even 8 110).Exact := (exact_sets (8, 110) (by decide)).1
theorem exact_11_121 : (even 11 121).Exact := (exact_sets (11, 121) (by decide)).1
theorem exact_16_120 : (even 16 120).Exact := (exact_sets (16, 120) (by decide)).1
/-- The polynomials of the groups, as words. -/
theorem moduli_sets : sets.map (fun s => moduli (List.ofFn (depth s.1 s.2))) =
    [[8219, 8231, 8245, 8275, 4105, 4119, 4129, 4147, 4149],
     [515, 529, 535, 539, 545, 283, 285, 299, 301, 313, 319, 333, 351, 355],
     [65579, 65581, 65593, 65599, 32771, 32785, 32791],
     [16417, 16427, 16435, 16441, 16447, 16467, 8219, 8231],
     [2053, 2071, 2091, 2093, 2119, 2147, 2149, 2161, 2171, 2189, 2197],
     [283, 285, 299, 301, 313, 319, 333, 351, 131, 137, 143, 145, 157, 167, 171, 185]] := by decide +kernel
/-- The test of the crate finds irreducible polynomials, so that each group is indexed by a field. -/
theorem irreducible_poly {w : ℕ} (l : 2 ≤ w) (h : irreducible w) : Irreducible (poly w) := by
  have m := poly_isMonicOfDegree (w := w) (by omega)
  refine (m.monic.irreducible_iff_lt_natDegree_lt fun e => ?_).2 fun q hq d dv => ?_
  · exact absurd (poly_injective (e.trans poly_one.symm)) (by omega)
  rw [m.natDegree_eq, Finset.mem_Ioc] at d
  obtain ⟨v, lv, rfl⟩ := exists_poly (q := q) (k := w.log2 / 2 + 1)
    (by rw [← natDegree_lt_iff_degree_lt hq.ne_zero]; omega)
  have z : v ≠ 0 := by rintro rfl; simp at d
  have o : v ≠ 1 := by rintro rfl; simp at d
  have := List.all_eq_true.1 h v (List.mem_range'_1.2 ⟨by omega, by rw [Nat.shiftLeft_eq, ← pow_succ']; omega⟩)
  exact bne_iff_ne.1 this (poly_injective (by rw [poly_pmod z, poly_zero, modByMonic_eq_zero_iff_dvd hq]; exact dv))
theorem irreducible_sets : ∀ s ∈ sets, ∀ w ∈ moduli (List.ofFn (depth s.1 s.2)), Irreducible (poly w) := fun s hs w hw =>
  (fun h : 2 ≤ w ∧ irreducible w => irreducible_poly h.1 h.2) (by revert s hs w hw; decide +kernel)
/-- Lists of words that pass the check hold the tables. -/
theorem words_hold {τ : ℕ} {d w : Fin τ → ℕ} (h : fits d w) {W : Words} (c : W.check d w) : W.Hold d w :=
  Words.hold_of_check h c
end Vrf.Vole.Crt
