import LossyFunctions.Cycle.Compile

/-!
# The construction is efficient, injective in one mode and lossy in the other

All that remains for it to be a lossy trapdoor function is that its two modes are indistinguishable.
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Function Regime

theorem negligible_of_never {X : ℕ → Type} {μ : ∀ n, Law (X n)} {E : ∀ n, X n → Prop} (h : ∀ n, ∀ x ∈ (μ n).support, ¬ E n x) :
    Negligible fun n => (μ n).pr (E n) := by
  simpa only [fun n => Law.pr_eq_zero_iff.2 (h n)] using Negligible.zero

theorem IsLossyFunction.mono {F : ∀ n, TwoModes n} {r r' : ℕ → ℝ} (h : IsLossyFunction F r) (le : ∀ᶠ n in atTop, r n ≤ r' n) :
    IsLossyFunction F r' :=
  { h with
    few_values := h.few_values.of_le (le.mono fun n le => by
      rw [abs_of_nonneg (Law.pr_nonneg _ _)]
      exact Law.pr_mono _ fun _ lt => (Real.rpow_le_rpow_of_exponent_le one_le_two le).trans_lt lt) }

theorem IsLossyTrapdoorFunction.mono {F : ∀ n, TwoModes n} {r r' : ℕ → ℝ} (h : IsLossyTrapdoorFunction F r)
    (le : ∀ᶠ n in atTop, r n ≤ r' n) : IsLossyTrapdoorFunction F r' := ⟨h.toIsLossyFunction.mono le, h.trapdoor⟩

variable (O : PerfectObfuscator) {P : PermutableFamily} {S : Sizes} {r : ℕ → ℕ}

theorem PerfectObfuscator.efficient_eval (S : Sizes) : Efficient fun n => uncurry (O.run (S.size n) n (2 * n)) := by
  unfold PerfectObfuscator.run
  efficient [O.efficient.eval.call₂, S.size_polyTime.ptime]

/-- A key that keeps `r` bits has at most `2 ^ r` values. -/
theorem PerfectObfuscator.few_values (C : Compiled S (keeping P r)) {n : ℕ} (fits : 2 * n ≤ S.size n)
    {key : Str (O.length (S.size n))} (mem : key ∈ (O.publish C n).support) :
    Nat.card (Set.range (O.run (S.size n) n (2 * n) key)) ≤ 2 ^ r n := by
  obtain ⟨K, same⟩ := O.run_publish C (show n ≤ S.size n by omega) fits mem
  calc _ ≤ Nat.card (Set.range fun y : Str (r n) => (P.perm (S.k n) (2 * n) K.2).symm (fit (2 * n) y)) :=
        Nat.card_mono (Set.toFinite _) (same ▸ Set.range_subset_iff.2 fun x => ⟨_, rfl⟩)
    _ ≤ _ := (Finite.card_range_le _).trans (by simp)

theorem isLossyTrapdoorFunction_construction (all : Compiled S (keeping P fun n => n)) (few : Compiled S (keeping P r))
    (fits : ∀ n, 2 * n ≤ S.size n) (hidden : Indistinguishable (O.publish all) (O.publish few)) :
    IsLossyTrapdoorFunction (construction O all few) fun n => r n := by
  have short (n) : n ≤ S.size n := by have := fits n; omega
  have hk := S.k_polyTime.ptime
  have hsize := S.size_polyTime.ptime
  have inverts (n K x) : (P.perm (S.k n) n K.1).symm (fit n (P.perm _ (2 * n) K.2 (keeping P (fun n => n) n (S.k n) K x))) = x := by
    simp [keeping, fit_fit (.inl (show n ≤ 2 * n by omega))]
  refine ⟨⟨O.samplable_publish all, O.samplable_publish few, O.efficient_eval S, negligible_of_never fun n key mem => ?_,
    negligible_of_never fun n key mem => ?_, hidden⟩, ?_⟩
  · obtain ⟨K, same⟩ := O.run_publish all (short n) (fits n) mem
    refine not_not.2 fun x y (h : O.run (S.size n) n (2 * n) key x = O.run (S.size n) n (2 * n) key y) => ?_
    rw [same] at h
    rw [← inverts n K x, h, inverts]
  · rw [Real.rpow_natCast]
    exact not_lt.2 (by exact_mod_cast O.few_values few (fits n) mem)
  -- The trapdoor is the pair of keys.
  · show ∃ (t : ℕ → ℕ) (draw : ∀ n, Law (Str (O.length (S.size n)) × Str (t n))) (invert : ∀ n, Str (t n) × Str (2 * n) → Str n),
      Samplable draw ∧ Efficient invert ∧ ∀ n, (draw n).map Prod.fst = O.publish all n ∧
        ∀ p ∈ (draw n).support, ∀ x, invert n (p.2, O.run (S.size n) n (2 * n) p.1 x) = x
    refine ⟨fun n => S.k n + S.k n,
      fun n => (unif _).bind fun K => ((O.scheme (S.size n)).obf (all.circuit n K)).map fun key => (key, Fin.append K.1 K.2),
      fun n p => (P.perm (S.k n) n (left p.1)).symm (fit n (P.perm (S.k n) (2 * n) (right p.1) p.2)),
      by efficient [O.efficient.obf.call, all.efficient.call], by efficient, fun n => ⟨rfl, fun p mem x => ?_⟩⟩
    obtain ⟨K, -, given⟩ := Law.mem_support_bind.1 mem
    obtain ⟨key, drawn, rfl⟩ := Law.mem_support_map.1 given
    simpa only [O.run_of_mem_support (h := keeping P (fun n => n) n (S.k n) K) (funext (all.computes n K)) (short n) (fits n) drawn,
      left_append, right_append] using inverts n K x

end LossyFunctions
