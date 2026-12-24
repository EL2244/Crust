import FourierGrowth.Modules.Bars
/-!
# With no variables, a module is a barcode (Section 4.3)

The paper quotes the classification of finitely generated graded modules over K[t]. Here is its proof. A non-zero vector
of lowest degree generates a bar. A coordinate at the far end of this bar, read back along `t`, is a projection onto it.
So the bar is a direct summand, and the rest is smaller.
-/
noncomputable section
namespace FourierGrowth.GradedModule
open CategoryTheory Limits Set Module

variable {K : Type} [Field K] {I : Set ℤ} [I.OrdConnected] {a z : ℤ} {M N : GradedModule K 0}

/-- The two kinds of bars. -/
inductive IsBar : GradedModule K 0 → Prop
  | line (a : ℤ) : IsBar (line K a)
  | bar {a b : ℤ} (lt : a < b) : IsBar (bar K a b)

theorem IsBar.isFinite : M.IsBar → M.IsFinite
  | .line _ => isFinite_line
  | .bar _ => isFinite_bar

/-! ## Splitting off a bar -/

section
variable (least : IsLeast I a) (low : ∀ j < a, Subsingleton (M.obj ⟨j⟩)) (far : z ∈ I) (le : a ≤ z)
  (stable : ∀ k ∈ I, ∀ _ : z ≤ k, Function.Bijective (M.act ⊥ z k))
include least low far stable

/-- Let the interval begin where `M` does, and let `M` not change in it after the degree `z`. Then a coordinate in
degree `z` extends to a map onto the bar. -/
theorem exists_to_interval (c : Dual K (M.obj ⟨z⟩)) :
    ∃ p : M ⟶ interval K I, ∀ v, (p.app ⟨a⟩ v).1 = c ((M.act ⊥ a z) v) := by
  classical
  have move (j) (mem : j ∈ I) : ∃ g : M.obj ⟨j⟩ →ₗ[K] M.obj ⟨z⟩,
      ∀ k (_ : j ≤ k) (_ : z ≤ k) v, (M.act ⊥ z k) (g v) = (M.act ⊥ j k) v := by
    obtain before | after := le_total j z
    · exact ⟨M.act ⊥ j z, by simp⟩
    · refine ⟨(LinearEquiv.ofBijective _ (stable j mem after)).symm, fun k _ _ v => ?_⟩
      obtain ⟨v, rfl⟩ := (stable j mem after).2 v
      simp
  choose! g moves using move
  refine ⟨homOfT (fun j => toOnlyIf K (j ∈ I) ∘ₗ c ∘ₗ g j) fun j k jk v => Subtype.ext ?_, fun v => ?_⟩
  · change (toOnlyIf K _ (c (g k _)) : K) = toOnlyIf K _ (toOnlyIf K _ (c (g j v)))
    simp only [coe_toOnlyIf]
    split_ifs with hk hj
    · refine congrArg c ((stable (max k z) (max_rec' (· ∈ I) hk far) (le_max_right ..)).1 ?_)
      rw [moves k hk _ (by omega) (by omega), moves j hj _ (by omega) (by omega)]
      simp
    · have zero := low j (not_le.1 fun aj => hj (I.Icc_subset least.1 hk ⟨aj, jk⟩))
      simp [zero.elim v 0]
    · rfl
  · have first := moves a least.1 z le le_rfl v
    rw [act_self] at first
    exact (coe_toOnlyIf ..).trans ((ite_eq_left least.1).trans (congrArg c first))

/-- So a vector of degree `a` that lives exactly as long as the interval generates a summand. -/
theorem exists_splitMono (v : M.obj ⟨a⟩) (lives : ∀ k (_ : a ≤ k), (M.act ⊥ a k) v = 0 ↔ k ∉ I) :
    ∃ f : interval K I ⟶ M, IsSplitMono f ∧ v ∈ range (f.app ⟨a⟩) := by
  have le := least.2 far
  obtain ⟨c, one⟩ := Module.Projective.exists_dual_eq_one K fun h => (lives z le).1 h far
  obtain ⟨p, coordinate⟩ := exists_to_interval least low far le stable c
  obtain ⟨f, rfl⟩ := exists_from_interval least v fun k le => (lives k le).2
  exact ⟨f, .mk' ⟨p, interval_ext least (Subtype.ext ((coordinate _).trans one))⟩, _, rfl⟩

end

/-- A non-zero vector of lowest degree lies in a bar that is a direct summand. -/
theorem IsFinite.exists_bar (finite : M.IsFinite) (low : ∀ j < a, Subsingleton (M.obj ⟨j⟩)) {v : M.obj ⟨a⟩}
    (nonzero : v ≠ 0) : ∃ X, IsBar X ∧ ∃ f : X ⟶ M, IsSplitMono f ∧ v ∈ range (f.app ⟨a⟩) := by
  by_cases dies : ∃ (b : ℤ) (_ : a ≤ b), (M.act ⊥ a b) v = 0
  · obtain ⟨b, ⟨le, dead⟩, first⟩ := Int.exists_least_of_bdd ⟨a, fun _ h => h.1⟩ dies
    have lt : a < b := le.lt_of_ne (by rintro rfl; exact nonzero (by simpa using dead))
    refine ⟨_, .bar lt, exists_splitMono (z := b - 1) (isLeast_Ico lt) low ⟨by omega, by omega⟩
      (fun k ⟨_, _⟩ _ => ?_) v fun k ak => ⟨fun h mem => (first k ⟨ak, h⟩).not_gt mem.2, fun out => ?_⟩⟩
    · obtain rfl : k = b - 1 := by omega
      exact Function.Involutive.bijective fun _ => by simp
    · have later : b ≤ k := not_lt.1 fun lt => out ⟨ak, lt⟩
      have stays := congrArg (M.act ⊥ b k) dead
      simpa using stays
  · obtain ⟨z, far, stable⟩ := ((Filter.eventually_ge_atTop a).and finite.bijective_powers).exists
    exact ⟨_, .line a, exists_splitMono isLeast_Ici low far (fun k _ => stable k) v fun k le =>
      iff_of_false (fun h => dies ⟨k, le, h⟩) (not_not.2 le)⟩

/-! ## The classification -/

open ZeroObject in
theorem IsFinite.cokernel (hM : M.IsFinite) (hN : N.IsFinite) (f : M ⟶ N) : IsFinite (cokernel f) :=
  have zero := isZero_zero (GradedModule K 0)
  have onto := (ShortComplex.exact_iff_epi (.mk (X₃ := 0) (cokernel.π f) 0 comp_zero) rfl).2 coequalizer.π_epi
  .of_exact (h := 𝟙 0) (gh := zero_comp) (ShortComplex.exact_cokernel f) onto (ShortComplex.exact_of_isZero_X₂ _ zero)
    hM hN (.of_isZero zero) (.of_isZero zero)

/-- New generators appear in only finitely many degrees. -/
theorem IsFinite.exists_degrees (finite : M.IsFinite) :
    ∃ s : Finset ℤ, ∀ j ∉ s, Function.Surjective (M.act ⊥ j (j + 1)) := by
  obtain ⟨a, low⟩ := finite.low.exists_forall_of_atBot
  obtain ⟨z, high⟩ := finite.high.exists_forall_of_atTop
  refine ⟨.Ico a z, fun j out => ?_⟩
  obtain before | after : j + 1 ≤ a ∨ z ≤ j := by grind
  exacts [fun _ => ⟨0, (low _ before).elim ..⟩, (high j after).2]

/-- **Every finitely generated module is a direct sum of bars.** -/
@[elab_as_elim]
theorem IsFinite.induction_on_bars {motive : ∀ M : GradedModule K 0, M.IsFinite → Prop}
    (zero : ∀ M hM, IsZero M → motive M hM)
    (sum : ∀ X N M hN hM, IsBar X → (M ≅ X ⊞ N) → motive N hN → motive M hM) (M) (finite) : motive M finite := by
  obtain ⟨s, generated⟩ := finite.exists_degrees
  induction size : ∑ j ∈ s, finrank K (M.obj ⟨j + 1⟩) using Nat.strong_induction_on generalizing M with | _ _ ih
  by_cases! trivial : ∀ j : ℤ, Subsingleton (M.obj ⟨j⟩)
  · exact zero M finite (M.isZero_iff.2 trivial)
  -- The lowest degree is a + 1, and `v` lies in it.
  obtain ⟨bound, low⟩ := finite.low.exists_forall_of_atBot
  obtain ⟨a, _, first⟩ := Int.exists_least_of_bdd
    ⟨bound, fun j (_ : Nontrivial _) => le_of_not_ge fun le => not_subsingleton _ (low j le)⟩ trivial
  replace low (j) (lt : j < a) := not_nontrivial_iff_subsingleton.1 (mt (first j) lt.not_ge)
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨v, nonzero⟩ := exists_ne (0 : M.obj ⟨a + 1⟩)
  have mem : a ∈ s := by_contra fun out =>
    have := low a (lt_add_one a)
    not_subsingleton _ (generated a out).subsingleton
  obtain ⟨X, isBar, f, _, w, rfl⟩ := finite.exists_bar low nonzero
  let q (j : ℤ) := ((cokernel.π f).app ⟨j⟩).hom
  have onto (j) : Function.Surjective (q j) := (ModuleCat.epi_iff_surjective _).1 inferInstance
  have splitting := ShortComplex.Splitting.ofExactOfRetraction _ (ShortComplex.exact_cokernel f) (retraction f)
    (IsSplitMono.id f) coequalizer.π_epi
  refine sum X _ M (isBar.isFinite.cokernel finite f) _ isBar splitting.isoBinaryBiproduct
    (ih _ (lt_of_lt_of_eq ?_ size) _ _ (fun j out => ?_) rfl)
  · have := finite.finiteDimensional
    have le (j) := LinearMap.finrank_le_finrank_of_surjective (onto j)
    have := Module.Finite.of_surjective _ (onto (a + 1))
    refine Finset.sum_lt_sum (fun _ _ => le _) ⟨a, mem, (le _).lt_of_ne fun same => nonzero ?_⟩
    have injective := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank same.symm).2 (onto _)
    exact (map_eq_zero_iff _ injective).1 congr($(cokernel.condition f).app ⟨a + 1⟩ w)
  · exact ((onto _).comp (generated j out)).forall.2 fun v => ⟨q j v, (app_act ..).symm⟩

/-- So Extⁱ vanishes for i ≥ 2. -/
theorem IsFinite.hasProjectiveDimensionLT (finite : M.IsFinite) : HasProjectiveDimensionLT M 2 := by
  induction M, finite using IsFinite.induction_on_bars with
  | zero M _ zero =>
    have := zero.hasProjectiveDimensionLT_zero
    exact hasProjectiveDimensionLT_of_ge M 0 2 zero_le_two
  | sum X N M _ _ isBar e ih =>
    have : HasProjectiveDimensionLT X 2 := by
      cases isBar with
      | line a => exact hasProjectiveDimensionLT_of_ge _ 1 2 one_le_two
      | bar lt => exact hasProjectiveDimensionLT_bar lt.le
    exact hasProjectiveDimensionLT_of_iso e.symm 2

end FourierGrowth.GradedModule
