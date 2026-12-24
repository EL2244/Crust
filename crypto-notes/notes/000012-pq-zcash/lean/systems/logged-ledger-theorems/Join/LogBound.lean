import Join.LazySealOracle
/-! The reader's error for any program of calls, with the mean number of calls to G' in the linear term. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace LoggedLedger
open TapeTheorems
namespace Wp
variable {W A O : Type} [Fintype A] (μ : W → Law A)
theorem val_le_val {k k' : (W → Option A) → O → ℝ} (h : ∀ tr o, k tr o ≤ k' tr o) (p : Wp W A O) : ∀ tr, p.val μ k tr ≤ p.val μ k' tr := by
  induction p with
  | done o => exact fun _ => h _ _
  | coin _ ν _ ih => exact fun _ => ν.E_mono fun _ => ih _ _
  | ask w nx ih => intro tr; rw [val, val]; cases tr w; exacts [Law.E_mono _ fun _ => ih _ _, ih _ _]
theorem val_lin (c : ℝ) (k k' : (W → Option A) → O → ℝ) (p : Wp W A O) :
    ∀ tr, p.val μ (fun t o => k t o + c * k' t o) tr = p.val μ k tr + c * p.val μ k' tr := by
  induction p with
  | done o => exact fun _ => rfl
  | coin _ ν _ ih => intro tr; simp only [val, ih, Law.E_add, Law.E_mul]
  | ask w nx ih => intro tr; simp only [val, ih]; cases tr w; exacts [by simp only [Option.elim_none, Law.E_add, Law.E_mul], rfl]
end Wp
namespace Wires
variable {A Pos Col Str R W O : Type} [Fintype A] [Inhabited Col] (V : Wires A Pos Col Str)
/-- The number of calls in the log. -/
noncomputable def asked (ts : V.Tab) : ℝ := {w | ts w ≠ none}.ncard
variable {V} {π : PolyMultLevels.Iop Pos Col R} {f : π.Format Str A} {ε : ℝ} {good : R × List (Pos → Col) → Prop}
  (μ : W → Law A) (em : V.W ↪ W) (law : ∀ w, μ (em w) = V.ν) (e0 : 0 ≤ ε)
include law e0
theorem log_step {c} (p : Wp W A O) : ∀ tr n m seen, p.Costs c n m → {w | (tr ∘ em) w ≠ none}.Finite →
    p.val μ (fun t _ => ind (∃ o rs, V.Holds π f (t ∘ em) o rs ∧ ¬ good (o, rs.map (V.desc (t ∘ em)))) + -ε * V.asked (t ∘ em)) tr ≤
      ind (¬ V.Inv π f ε good seen (tr ∘ em)) + -ε * V.asked (tr ∘ em) + (n * seen.length + 2 * n ^ 2 + n) / Fintype.card V.Lab := by
  induction p with
  | done o => exact fun _ _ _ _ _ _ => (add_le_add (ind_mono fun ⟨_, _, y, z⟩ i => z (i.sound y)) le_rfl).trans (le_add_of_nonneg_right (by positivity))
  | coin _ ν _ ih => exact fun _ _ _ _ x fin => ν.E_le fun i => ih i _ _ _ _ (x i) fin
  | ask w nx ih =>
    intro tr n m seen ⟨n0, _, x⟩ fin
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero n0.ne'
    have up : ((n : ℝ) * seen.length + 2 * n ^ 2 + n) / Fintype.card V.Lab ≤
        ((n + 1 : ℕ) * seen.length + 2 * (n + 1 : ℕ) ^ 2 + (n + 1 : ℕ)) / Fintype.card V.Lab := by gcongr <;> omega
    rw [Wp.val]
    cases e : tr w with
    | some a => exact (ih a _ _ _ seen (x a) fin).trans (add_le_add le_rfl up)
    | none =>
      by_cases r : ∃ u, em u = w
      swap
      · refine Law.E_le _ fun a => ?_
        have q := Function.update_comp_eq_of_forall_ne tr (some a) fun u y => r ⟨u, y⟩
        exact (ih a _ _ _ seen (x a) (q.symm ▸ fin)).trans (q.symm ▸ add_le_add le_rfl up)
      obtain ⟨u, rfl⟩ := r
      have q := fun a => Function.update_comp_eq_of_injective tr em.injective u (some a)
      have s : ∀ a, {w | Function.update (tr ∘ em) u (some a) w ≠ none} = insert u {w | (tr ∘ em) w ≠ none} := fun a => Set.ext fun w => by
        by_cases y : w = u <;> simp [y]
      have k : ∀ a, V.asked (Function.update (tr ∘ em) u (some a)) = V.asked (tr ∘ em) + 1 := fun a => by
        rw [asked, s, Set.ncard_insert_of_notMem (by simp [e]) fin]; push_cast; rfl
      have l : ((V.flds u ++ seen).length : ℝ) ≤ seen.length + 3 := by
        have := V.three u
        exact_mod_cast (by rw [List.length_append]; omega : (V.flds u ++ seen).length ≤ seen.length + 3)
      have i : V.ν.P (fun a => ¬ V.Inv π f ε good (V.lab a :: (V.flds u ++ seen)) (Function.update (tr ∘ em) u (some a))) ≤
          ind (¬ V.Inv π f ε good seen (tr ∘ em)) + (ε + (seen.length + 3) / Fintype.card V.Lab) := by
        by_cases i : V.Inv π f ε good seen (tr ∘ em)
        · rw [ind_neg (not_not.mpr i), zero_add]; exact (i.fresh e0 e).trans (by gcongr)
        · rw [ind_pos i]; exact (Law.P_le_one _ _).trans (le_add_of_nonneg_right (by positivity))
      rw [Option.elim_none, law]
      refine (Law.E_mono _ (g := fun a => ind (¬ V.Inv π f ε good (V.lab a :: (V.flds u ++ seen)) (Function.update (tr ∘ em) u (some a))) +
        (-ε * (V.asked (tr ∘ em) + 1) + (n * (seen.length + 4) + 2 * n ^ 2 + n) / Fintype.card V.Lab)) fun a => ?_).trans ?_
      · refine (ih a _ n _ (V.lab a :: (V.flds u ++ seen)) (x a) (by rw [q, s]; exact fin.insert u)).trans ?_
        have : ((V.lab a :: (V.flds u ++ seen)).length : ℝ) ≤ seen.length + 4 := by rw [List.length_cons]; push_cast; linarith
        rw [q, k, add_assoc]
        gcongr
      · rw [Law.E_add, Law.E_const]
        refine (add_le_add i le_rfl).trans (le_of_eq ?_)
        push_cast; ring
/-- If the rounds are safe with error ε, the log holds a run that is not good with chance at most ε E Q' + 2 (T + 1)^2 / |Lab|. -/
theorem log_bound (safe : Safe V.ν ε good π f []) (p : Wp W A O) {c T m} (costs : p.Costs c T m) :
    p.val μ (fun t _ => ind (∃ o rs, V.Holds π f (t ∘ em) o rs ∧ ¬ good (o, rs.map (V.desc (t ∘ em))))) (fun _ => none) ≤
      ε * p.val μ (fun t _ => V.asked (t ∘ em)) (fun _ => none) + 2 * (T + 1) ^ 2 / Fintype.card V.Lab := by
  have h := log_step (π := π) (f := f) (good := good) μ em law e0 p (fun _ => none) T m [] costs (by simp)
  rw [Wp.val_lin, ind_neg (p := ¬ V.Inv π f ε good [] ((fun _ => none) ∘ em)) (not_not.mpr (start safe)), show V.asked ((fun _ => none) ∘ em) = 0 by simp [asked]] at h
  have : ((T : ℝ) * ([] : List V.Lab).length + 2 * T ^ 2 + T) / Fintype.card V.Lab ≤ 2 * (T + 1) ^ 2 / Fintype.card V.Lab := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have := T.cast_nonneg (α := ℝ)
    simp only [List.length_nil, Nat.cast_zero]
    nlinarith
  linarith
end Wires
end LoggedLedger
