import TweakableRounds.Definitions
import TweakableRounds.Background.Probability

/-!
# Lazy sampling of one S-box (Section 5.3)

The proof runs the network backward, so a partial permutation `G` is given by the set `K` of its outputs and by any permutation `σ`
that contains it. The paper's `P_G(v, u)` is `(extension K σ).pr fun π => π.symm ∘ v = u`.
-/

noncomputable section
namespace TweakableRounds
open Finset Function Equiv

variable {X : Type} {w : ℕ} {K K' : Finset X} {σ π : Perm X} {u v : Fin w → X}

@[simp] theorem blockwise_apply (π : Perm X) (v : Fin w → X) : blockwise π v = π ∘ v := rfl
@[simp] theorem blockwise_symm_apply (π : Perm X) (v : Fin w → X) : (blockwise π).symm v = π.symm ∘ v := rfl

/-- Some block of the state lies in `K`. -/
def Hits (K : Finset X) (v : Fin w → X) : Prop := ∃ a, v a ∈ K

/-- Definition 5.6: the blocks of the state are distinct and lie outside `K`. -/
def Fresh (K : Finset X) (v : Fin w → X) : Prop := Injective v ∧ ∀ a, v a ∉ K

/-- `π` has the same entries as `σ` at the outputs in `K`. -/
def AgreeOn (K : Finset X) (σ π : Perm X) : Prop := Set.EqOn π.symm σ.symm K

theorem Fresh.anti (h : Fresh K' v) (sub : K ⊆ K') : Fresh K v := ⟨h.1, fun a ha => h.2 a (sub ha)⟩

namespace AgreeOn

theorem apply_eq (h : AgreeOn K σ π) {a : X} (ha : σ a ∈ K) : π a = σ a := by
  simpa using (congrArg π (h ha)).symm

/-- Whether an input is fresh does not depend on the extension. -/
theorem fresh (h : AgreeOn K σ π) (hu : Fresh K (σ ∘ u)) : Fresh K (π ∘ u) :=
  ⟨π.injective.comp hu.1.of_comp, fun a ha => hu.2 a (by rwa [comp_apply, apply_eq h.symm ha])⟩

end AgreeOn

variable [DecidableEq X]

/-- The set of blocks of a state. -/
def blocks (v : Fin w → X) : Finset X := univ.image v

@[simp] theorem mem_blocks {b : X} : b ∈ blocks v ↔ ∃ a, v a = b := by simp [blocks]
theorem card_blocks_le (v : Fin w → X) : #(blocks v) ≤ w := card_image_le.trans (by simp)

instance : Decidable (Hits K v) := Classical.dec _
instance : Decidable (Fresh K v) := Classical.dec _

variable [Fintype X]

/-- A uniform permutation among those that have the entries of `σ` at the outputs in `K`. -/
def extension (K : Finset X) (σ : Perm X) : Law (Perm X) := (unif (Perm X)).cond (AgreeOn K σ)

/-- The number of fresh states, (N - |K|)_w. -/
def freshCount (K : Finset X) (w : ℕ) : ℕ := #{v : Fin w → X | Fresh K v}

theorem pr_agreeOn_pos (K : Finset X) (σ : Perm X) : 0 < (unif (Perm X)).pr (AgreeOn K σ) := pr_unif_pos ⟨σ, Set.eqOn_refl _ _⟩

theorem mem_support_extension : π ∈ (extension K σ).support ↔ AgreeOn K σ π := by
  rw [extension, Law.mem_support_cond (pr_agreeOn_pos K σ), and_iff_right (mem_support_unif π)]

theorem AgreeOn.extension_eq (h : AgreeOn K σ π) : extension K π = extension K σ :=
  congrArg (unif _).cond (funext fun _ => propext ⟨(·.trans h), (·.trans h.symm)⟩)

/-- Equation (5.3): the probability of some more entries. -/
theorem pr_extension_agreeOn (K B : Finset X) (σ : Perm X) :
    (extension K σ).pr (AgreeOn B σ) = 1 / (Fintype.card X - #K).descFactorial #(B \ K) := by
  have uniform (A : Finset X) : (unif (Perm X)).pr (AgreeOn A σ) = 1 / (Fintype.card X).descFactorial #A := by
    rw [← pr_perm_forall_mem_eq A (x := σ.symm) (y := id) σ.symm.injective.injOn injective_id.injOn]
    exact Law.pr_congr _ fun π => forall₂_congr fun b _ => by rw [symm_apply_eq, eq_comm, id]
  have both : ((unif (Perm X)).pr fun π => AgreeOn K σ π ∧ AgreeOn B σ π) = (unif (Perm X)).pr (AgreeOn (B ∪ K) σ) :=
    Law.pr_congr _ fun π => by simp only [AgreeOn, coe_union, Set.eqOn_union, and_comm]
  rw [extension, Law.pr_cond (pr_agreeOn_pos K σ), div_eq_iff (pr_agreeOn_pos K σ).ne', both, uniform, uniform, ← card_sdiff_add_card,
    ← Nat.descFactorial_mul_descFactorial (Nat.le_add_left #K _), Nat.add_sub_cancel, Nat.cast_mul, one_div_mul_one_div]

/-- The denominator in (5.3) is large as long as there is room for the `m` old entries and the `k` new ones. -/
theorem pow_le_descFactorial_sub {a : ℝ} {N m k : ℕ} (nonneg : 0 ≤ a) (room : a + m + k ≤ N) : a ^ k ≤ (N - m).descFactorial k := by
  have : (N : ℝ) ≤ (N - m + 1 - k : ℕ) + m + k := by norm_cast; omega
  exact (pow_le_pow_left₀ (b := ((N - m + 1 - k : ℕ) : ℝ)) nonneg (by linarith) k).trans (mod_cast Nat.pow_sub_le_descFactorial _ k)

/-- The matrix `P_G` is doubly stochastic. -/
theorem sum_ex_symm_comp (μ : Law (Perm X)) (φ : (Fin w → X) → ℝ) :
    ∑ v : Fin w → X, (μ.ex fun π => φ (π.symm ∘ v)) = ∑ u, φ u := by
  rw [← Law.ex_sum, ← μ.ex_const (∑ u, φ u)]
  exact μ.ex_congr fun π => Equiv.sum_comp (blockwise π).symm φ

/-- An S-box treats all fresh outputs alike. -/
theorem Fresh.ex_extension_eq {v' : Fin w → X} (hv : Fresh K v) (hv' : Fresh K v') (σ : Perm X) (φ : (Fin w → X) → ℝ) :
    ((extension K σ).ex fun π => φ (π.symm ∘ v)) = (extension K σ).ex fun π => φ (π.symm ∘ v') := by
  classical
  have inj {z : Fin w → X} (hz : Fresh K z) : Injective (Sum.elim (Subtype.val : K → X) z) :=
    Subtype.val_injective.sumElim hz.1 fun b a e => hz.2 a (e ▸ b.2)
  obtain ⟨ρ, hρ⟩ := Perm.exists_extending_pair _ _ (inj hv) (inj hv')
  have fixes (b) (hb : b ∈ K) : ρ.symm b = b := ρ.symm_apply_eq.2 (hρ (.inl ⟨b, hb⟩)).symm
  have moves (π : Perm X) : (ρ * π).symm ∘ v' = π.symm ∘ v :=
    funext fun a => congrArg π.symm (ρ.symm_apply_eq.2 (hρ (.inr a)).symm)
  have agree (π : Perm X) : AgreeOn K σ (ρ * π) ↔ AgreeOn K σ π :=
    forall₂_congr fun b hb => by rw [show (ρ * π).symm b = π.symm (ρ.symm b) from rfl, fixes b hb]
  simp only [extension, Law.ex_cond (pr_agreeOn_pos K σ)]
  rw [← ex_unif_comp (law_mul_left ρ) fun π => if AgreeOn K σ π then φ (π.symm ∘ v') else 0]
  simp only [moves, agree]

/-- The preimage of a fresh output is spread flat. -/
theorem Fresh.freshCount_mul_ex_le (hv : Fresh K v) (σ : Perm X) {φ : (Fin w → X) → ℝ} (nonneg : ∀ u, 0 ≤ φ u) :
    freshCount K w * ((extension K σ).ex fun π => φ (π.symm ∘ v)) ≤ ∑ u, φ u := by
  rw [← sum_ex_symm_comp (extension K σ), freshCount, ← nsmul_eq_mul, ← sum_const,
    sum_congr rfl fun v' hv' => hv.ex_extension_eq (mem_filter.1 hv').2 σ φ]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Law.ex_nonneg _ _ fun _ => nonneg _

/-- The image of a fresh input is uniform on the fresh outputs. -/
theorem Fresh.pr_extension_join (hu : Fresh K (σ ∘ u)) (v : Fin w → X) :
    ((extension K σ).pr fun π => π.symm ∘ v = u) = if Fresh K v then 1 / (freshCount K w : ℝ) else 0 := by
  have blocked (v : Fin w → X) (hv : ¬Fresh K v) : ((extension K σ).pr fun π => π.symm ∘ v = u) = 0 :=
    Law.pr_eq_zero_iff.2 fun π hπ e => hv (by simpa [← e, comp_def] using (mem_support_extension.1 hπ).fresh hu)
  split_ifs with hv
  · have total : ∑ v' : Fin w → X, ((extension K σ).pr fun π => π.symm ∘ v' = u) = 1 := by
      simp only [Law.pr_eq]
      rw [sum_ex_symm_comp _ fun z => if z = u then 1 else 0]
      simp
    refine eq_one_div_of_mul_eq_one_right (.trans ?_ total)
    rw [freshCount, ← nsmul_eq_mul, ← sum_const, sum_filter]
    refine sum_congr rfl fun v' _ => ?_
    split_ifs with hv'
    · simp only [Law.pr_eq]
      exact hv.ex_extension_eq hv' σ fun z => if z = u then 1 else 0
    · exact (blocked v' hv').symm
  · exact blocked v hv

variable [Nonempty X]

theorem pr_unif_hits_le (K : Finset X) : (unif (Fin w → X)).pr (Hits K) ≤ w * (#K / Fintype.card X) := by
  unfold Hits
  simpa using Law.pr_exists_le_card_mul_const (unif (Fin w → X)) (E := fun a v => v a ∈ K) (p := #K / Fintype.card X)
    fun a => by rw [unif_fun, Law.pr_pi_apply (fun _ => unif X) a (· ∈ K), pr_unif_mem]

/-- Equation (5.2): most states are fresh. -/
theorem pr_unif_not_fresh_le (K : Finset X) :
    ((unif (Fin w → X)).pr fun v => ¬Fresh K v) ≤ w * (#K + w) / Fintype.card X := by
  refine (Law.pr_le_add _ (F := Hits K) (G := fun v => ¬Injective v) fun v h => by
    simp only [Fresh, Hits] at h ⊢; grind).trans ((add_le_add (pr_unif_hits_le K) pr_not_injective).trans_eq ?_)
  rw [Fintype.card_fin]
  ring

end TweakableRounds
