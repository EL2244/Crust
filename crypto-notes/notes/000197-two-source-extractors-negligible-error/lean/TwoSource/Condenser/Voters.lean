import TwoSource.GoodSeeds.Definition

/-!
# Voters with one good seed are almost independent

A voter extracts two strings from its source, and votes 1 if they are equal. If either of its two seeds is good, that
string looks uniform given the voter's other string and the strings of a few other voters. So the voter votes 1 with
probability almost exactly `1 / |β|`, whatever these others do.
-/

noncomputable section

namespace TwoSource

variable {Ω ι α Seed Advice β V : Type} [Fintype β] [Nonempty β] {μ : Law Ω} {ε : ℝ}

/-- An almost uniform string equals a given one with probability about `1 / |β|`. -/
theorem abs_pr_and_eq_sub_le {ζ : Type} {A : Ω → β} {Z : Ω → ζ} (h : μ.UniformGiven A Z ε) (E : ζ → Prop)
    (f : ζ → β) :
    |(μ.pr fun ω => E (Z ω) ∧ A ω = f (Z ω)) - (μ.pr fun ω => E (Z ω)) * (Fintype.card β : ℝ)⁻¹| ≤ ε := by
  classical
  have density (z : ζ) : ((unif β).pr fun b => E z ∧ b = f z) = (if E z then 1 else 0) * (Fintype.card β : ℝ)⁻¹ := by
    by_cases hz : E z <;> simp [hz, pr_unif_eq]
  have := h.abs_test_le fun z b => E z ∧ b = f z
  simpa only [Law.ex_testFunction, density, Law.ex_mul_const, ← Law.pr_eq] using this

/-- The voter `v` reads the source `X (i v)` with the two seeds `seed v` and the two advice strings `advice v`. If no
advice is used twice on the same source, and every voter has a good seed, then all voters vote 1 with almost the
probability that independent voters would. -/
theorem voters_almost_independent {f : α → Seed → Advice → β} {X : ι → Ω → α} {t : ℕ} (i : V → ι)
    (seed : V → Bool → Seed) (advice : V → Bool → Advice) (U : Finset V) (few : U.card ≤ t)
    (fresh : ∀ v ∈ U, ∀ w ∈ U, ∀ c c', i v = i w → advice v c = advice w c' → v = w ∧ c = c')
    (good : ∀ v ∈ U, ∃ c, GoodSeed f μ X (i v) (2 * t) ε (seed v c)) :
    |(μ.pr fun ω => ∀ v ∈ U,
        f (X (i v) ω) (seed v false) (advice v false) = f (X (i v) ω) (seed v true) (advice v true)) -
      (Fintype.card β : ℝ)⁻¹ ^ U.card| ≤ U.card * ε := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | insert v U new ih =>
    rw [Finset.card_insert_of_notMem new] at few ⊢
    have self := Finset.mem_insert_self v U
    have old {w : V} (h : w ∈ U) : w ∈ insert v U := Finset.mem_insert_of_mem h
    have others := ih (by omega) (fun v hv w hw => fresh v (old hv) w (old hw)) fun w hw => good w (old hw)
    obtain ⟨c, hc⟩ := good v self
    -- The string of `v` with the good seed is almost uniform given all the other strings.
    let other : Option (U × Bool) → V × Bool := fun j => j.elim (v, !c) fun w => (w.1, w.2)
    have uniform := hc (advice v c) (Option (U × Bool)) (fun j => i (other j).1)
      (fun j => seed (other j).1 (other j).2) (fun j => advice (other j).1 (other j).2) (by simp; omega) <| by
        rintro (_ | ⟨w, c'⟩) same
        · simpa using (fresh v self v self (!c) c rfl (Prod.mk.inj same).2).2
        · exact new ((fresh w (old w.2) v self c' c (Prod.mk.inj same).1 (Prod.mk.inj same).2).1 ▸ w.2)
    have step := abs_pr_and_eq_sub_le uniform (fun z => ∀ w, z (some (w, false)) = z (some (w, true))) (· none)
    let votes (w : V) (ω : Ω) : Prop :=
      f (X (i w) ω) (seed w false) (advice w false) = f (X (i w) ω) (seed w true) (advice w true)
    set p := (Fintype.card β : ℝ)⁻¹
    replace step : |(μ.pr fun ω => ∀ w ∈ insert v U, votes w ω) - (μ.pr fun ω => ∀ w ∈ U, votes w ω) * p| ≤ ε := by
      refine le_of_eq_of_le (congrArg₂ (fun x y => |x - y * p|) (μ.pr_congr fun ω => ?_)
        (μ.pr_congr fun ω => Subtype.forall')) step
      rw [Finset.forall_mem_insert, and_comm]
      exact and_congr Subtype.forall' (by cases c; exacts [Iff.rfl, eq_comm])
    have small : |p| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos)
    have scaled : |(μ.pr fun ω => ∀ w ∈ U, votes w ω) * p - p ^ (U.card + 1)| ≤ U.card * ε := by
      rw [pow_succ, ← sub_mul, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) small).trans others
    exact (abs_sub_le _ _ _).trans ((add_le_add step scaled).trans_eq (by push_cast; ring))

end TwoSource
