import BraidConjugacy.Leaf.Walk
import BraidConjugacy.Algorithms.Orbit

/-!
# The part of the disc that a braid stretches

The iterates of any essential loop fill the whole piece outside the tubes, and the returns of the attracting leaf lie in
this piece. We describe the piece by its loops, and call them the core of the braid.
-/

noncomputable section

namespace BraidConjugacy

variable {n : ℕ} {a r u v w x : F} {g γ φ : Braid} {m : ℤ}

/-- The loops that are fixed by every braid that fixes the iterates of some essential loop. -/
def core (n : ℕ) (g : Braid) : Set F := {x | ∀ γ ∈ Br 0 n, ∀ a, Essential n a → FixesIterates γ g a → γ • x = x}

/-- A conjugator takes core to core. -/
theorem smul_mem_core_conj (hφ : φ ∈ Br 0 n) (hx : x ∈ core n g) : φ • x ∈ core n (φ * g * φ⁻¹) := by
  intro γ hγ a ha fixes
  have := hx (φ⁻¹ * γ * φ) (mul_mem (mul_mem (inv_mem hφ) hγ) hφ) _ (ha.smul (inv_mem hφ)) fun k => by
    simpa only [conj_zpow, mul_smul, inv_smul_eq_iff] using fixes k
  simpa only [mul_smul, inv_smul_eq_iff] using this

theorem smul_mem_core (hφ : φ ∈ Br 0 n) (comm : Commute φ g) (hx : x ∈ core n g) : φ • x ∈ core n g := by
  simpa only [comm.eq, mul_inv_cancel_right] using smul_mem_core_conj hφ hx

theorem zpow_smul_mem_core (hg : g ∈ Br 0 n) (hx : x ∈ core n g) (k : ℤ) : g ^ k • x ∈ core n g :=
  smul_mem_core (zpow_mem hg k) ((Commute.refl g).zpow_left k) hx

theorem turns_smul_mem_core (hg : g ∈ Br 0 n) (hx : x ∈ core n g) (j : ℤ) : turn n ^ j • x ∈ core n g :=
  smul_mem_core (zpow_mem (turn_mem n) j) ((commute_turn hg).zpow_left j) hx

/-- Already `n + 1` iterates of a loop fill the core. -/
theorem fixes_core (hg : g ∈ Br 0 n) (hγ : γ ∈ Br 0 n) (ha : Essential n a)
    (h : ∀ i ≤ n, γ • g ^ (i : ℤ) • a = g ^ (i : ℤ) • a) (hx : x ∈ core n g) : γ • x = x :=
  hx γ hγ a ha (fixing_iterates hg ha.toIsLoop hγ (by simpa only [zpow_natCast] using h))

/-- A braid that fixes the iterates of one loop fixes those of a loop in every basin. -/
theorem Stretches.exists_fixed_in_basin (hg : Stretches n g) (hγ : γ ∈ Br 0 n) (ha : Essential n a)
    (fixes : FixesIterates γ g a) (hx : Essential n x) : ∃ b ∈ basin g x, FixesIterates γ g b := by
  obtain ⟨w, walk, rfl, covers⟩ := hg.exists_walk ha
  obtain ⟨j, j₀, j₁⟩ := exists_turns_between ha hx
  obtain ⟨i, hi, mem⟩ := covers _ j₀ j₁
  have := walk.induction (P := fun k => FixesIterates γ g (w k)) fixes (fun _ _ step => step.fixesIterates) i hi
  refine ⟨turn n ^ (-j) • w i, ?_, fun k => ?_⟩
  · have := act_mem_basin (turn n ^ (-j)) (mem_basin_symm mem)
    rwa [((commute_turn hg.mem).zpow_left _).eq, mul_inv_cancel_right, zpow_smul_zpow, neg_add_cancel, zpow_zero,
      one_smul] at this
  · rw [← turns_smul_comm (zpow_mem hg.mem k), ← turns_smul_comm hγ, this]

/-- **The returns on an axis lie in the core.** -/
theorem Stretches.mem_core_of_onAxis (hg : Stretches n g) (ha : Essential n a) (hu : OnAxis g a m 0 u) :
    u ∈ core n g := by
  intro γ hγ c hc fixes
  obtain ⟨b, hb, fixed⟩ := hg.exists_fixed_in_basin hγ hc fixes ha
  obtain ⟨-, i, -, hi⟩ := zpow_smul_mem (mem_basin_symm hb) m
  obtain ⟨j, -, hj, -⟩ := zpow_smul_mem (mem_basin_symm hb) 0
  exact fixed_of_mem_crossings (fixed i) (fixed j) (hu.mem _ (zpow_smul_mem hb i) _ (zpow_smul_mem hb j) hi hj)

/-- If the braid stretches, then every basin has an axis. -/
theorem Stretches.exists_onAxis (hg : Stretches n g) (ha : Essential n a) (up : a < g • a) :
    ∃ u, OnAxis g a (iterations n - 1) 0 u := by
  obtain ⟨u, -, hu⟩ :=
    ((disc n).exists_onAxis (disc_invariant hg.mem) ha.toIsLoop up).resolve_left (hg.not_revealsFixed ha)
  exact ⟨u, hu.mono up (by rw [iterations_eq]; omega) le_rfl⟩

theorem Steady.essential_of_onAxis (hg : Steady n g) (ha : Essential n a) (hu : OnAxis g a m 0 u) : Essential n u :=
  hg.essential_of_return ha (hu.mem_returns (zpow_smul_mem_basin _) le_rfl)

/-- A braid that fixes the core moves any loop by at most one iteration. -/
theorem Stretches.smul_mem_uIcc (hg : Stretches n g) (hγ : γ ∈ Br 0 n) (ha : Essential n a)
    (fixes : FixesIterates γ g a) (hx : Essential n x) (t : ℤ) :
    g ^ t • γ • x ∈ Set.uIcc (g ^ (t - 1) • x) (g ^ (t + 1) • x) := by
  have key {g : Braid} (hg : Stretches n g) (fixes : FixesIterates γ g a) (up : x < g • x) (t : ℤ) :
      g ^ (t - 1) • x ≤ g ^ t • γ • x ∧ g ^ t • γ • x ≤ g ^ (t + 1) • x := by
    obtain ⟨b, hb, fixed⟩ := hg.exists_fixed_in_basin hγ ha fixes hx
    obtain ⟨i, i₀, i₁⟩ := exists_floor (lt_smul_of_mem_basin up hb) (mem_basin_symm hb)
    have γ₀ := fixed i ▸ (act_le_act γ).2 i₀
    have γ₁ := fixed (i + 1) ▸ (act_le_act γ).2 i₁.le
    constructor
    · conv_rhs => rw [← sub_add_cancel t 1, ← zpow_smul_smul]
      exact (act_le_act _).2 (i₁.le.trans (by rwa [← smul_zpow_smul, act_le_act]))
    · rw [← zpow_smul_smul, act_le_act]
      exact γ₁.trans (by rwa [← smul_zpow_smul, act_le_act])
  rcases lt_or_gt_of_ne (hg.moved hx) with down | up
  · have := key hg.inv fixes.inv (lt_inv_smul down) (-t)
    simp only [inv_zpow', neg_neg, show -(-t - 1) = t + 1 by omega, show -(-t + 1) = t - 1 by omega] at this
    exact Set.Icc_subset_uIcc' this
  · exact Set.Icc_subset_uIcc (key hg fixes up t)

/-- A return that lies between two returns on the axis is on the axis. -/
theorem OnAxis.between (hu : OnAxis g a m 0 u) (hv : OnAxis g a m 0 v) (ha : Simple a) (hw : w ∈ returns r a)
    (after : Before a u w) (before : Before a w v) : OnAxis g a m 0 w := by
  refine ⟨hw.2, fun r' ⟨_, p, _, hp⟩ s hs late early => ?_⟩
  have key (q : ℤ) (h : g ^ m • a ≤ g ^ q • a) : w ∈ crossings (g ^ q • a) s := by
    have mem := mem_crossings_of_encloses hw.1 (hv.mem_returns (zpow_smul_mem_basin q) h).1 before
    exact inv_mem_crossings.1 (mem_crossings_of_encloses (inv_mem_crossings.2 mem)
      (inv_mem_crossings.2 (hu.mem _ (zpow_smul_mem_basin q) s hs h early))
      (after.inv (ha.act _) ha (hu.mem_returns (zpow_smul_mem_basin q) h).1 ⟨mem, hw.2⟩))
  exact mem_crossings_of_between (key m le_rfl) (key p (late.trans hp)) (Set.mem_uIcc_of_le late hp)

end BraidConjugacy
