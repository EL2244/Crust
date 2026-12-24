import AESIndependence.Angles.Representation
import Shared.Algebra.Groups.WordLength

/-!
# A finite object has a gap (Step 2 of Lemma 12.7)

Averaging over a few subgroups in turn shrinks, by a constant factor, whatever the group that they generate does not
fix. The factor depends only on the number of the subgroups and on the order of that group.

The paper argues that there are only finitely many cases. Here we use the length that the vector loses. If it loses
little, then every generator moves it little, and every element of the group is a short product of generators.
-/

noncomputable section
namespace OptimalRounds.Sparse
open AESIndependence

variable {G E : Type} [Group G] [Finite G] [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ρ : OrthRep G E)

/-- The product of the averages over a list of subgroups. The last of them is applied first. -/
def sweep (Xs : List (Subgroup G)) : Module.End ℝ E := (Xs.map ρ.avg).prod

@[simp] theorem sweep_nil (u : E) : sweep ρ [] u = u := rfl

@[simp] theorem sweep_cons (X : Subgroup G) (Xs : List (Subgroup G)) (u : E) :
    sweep ρ (X :: Xs) u = ρ.avg X (sweep ρ Xs u) := rfl

theorem norm_sweep_le (Xs : List (Subgroup G)) (u : E) : ‖sweep ρ Xs u‖ ≤ ‖u‖ := by
  induction Xs with
  | nil => rfl
  | cons X Xs ih => exact ((ρ.isProjection X).norm_le _).trans ih

/-- A vector that loses little length ends near a fixed vector of each subgroup. -/
theorem sweep_near_fixed {Xs : List (Subgroup G)} {u : E} {δ : ℝ} (hδ : 0 ≤ δ)
    (loss : ‖u‖ ^ 2 - ‖sweep ρ Xs u‖ ^ 2 ≤ δ ^ 2) :
    ∀ X ∈ Xs, ∃ v, ρ.Fixed X v ∧ ‖sweep ρ Xs u - v‖ ≤ Xs.length * δ := by
  induction Xs with
  | nil => simp
  | cons Y Xs ih =>
    rw [sweep_cons] at loss ⊢
    refine List.forall_mem_cons.2
      ⟨⟨_, ρ.fixed_avg Y (sweep ρ Xs u), by rw [sub_self, norm_zero]; positivity⟩, fun X hX => ?_⟩
    obtain ⟨v, fixed, near⟩ := ih (by linarith [(ρ.isProjection Y).sq_norm_le (sweep ρ Xs u)]) X hX
    have step : ‖ρ.avg Y (sweep ρ Xs u) - sweep ρ Xs u‖ ≤ δ := le_of_pow_le_pow_left₀ two_ne_zero hδ <| by
      rw [norm_sub_rev, (ρ.isProjection Y).sq_norm_sub]
      linarith [pow_le_pow_left₀ (norm_nonneg _) (norm_sweep_le ρ Xs u) 2]
    refine ⟨v, fixed, (norm_sub_le_norm_sub_add_norm_sub _ (sweep ρ Xs u) v).trans ?_⟩
    rw [List.length_cons, Nat.cast_succ]
    linarith

/-- If the generators of a finite group move `v` little, then so does every element. -/
theorem moves_little {S : Set G} {v : E} {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ g ∈ S, ‖ρ g v - v‖ ≤ ε) :
    ∀ g ∈ Subgroup.closure S, ‖ρ g v - v‖ ≤ Nat.card (Subgroup.closure S) * ε := fun g hg => by
  have words (w : List (Subgroup.closure S)) (hw : ∀ s ∈ w, s.1 ∈ S) : ‖ρ w.prod.1 v - v‖ ≤ w.length * ε := by
    induction w with
    | nil => simp
    | cons s w ih =>
      obtain ⟨hs, hw⟩ := List.forall_mem_cons.1 hw
      refine (norm_sub_le_norm_sub_add_norm_sub _ (ρ s v) v).trans ?_
      rw [List.prod_cons, Subgroup.coe_mul, ρ.mul_apply, ← map_sub, ρ.norm_map, List.length_cons, Nat.cast_succ]
      linarith [ih hw, h s hs]
  obtain ⟨w, short, letters, product⟩ :=
    Group.exists_list_prod_eq (Subgroup.closure_closure_coe_preimage (k := S)) ⟨g, hg⟩
  have bound := words w letters
  rw [product] at bound
  exact bound.trans (by gcongr)

theorem norm_sub_avg_le {Z : Subgroup G} {v : E} {ε : ℝ} (h : ∀ g ∈ Z, ‖ρ g v - v‖ ≤ ε) : ‖v - ρ.avg Z v‖ ≤ ε := by
  let _ := Fintype.ofFinite Z
  have pos : (0 : ℝ) < Fintype.card Z := Nat.cast_pos.2 Fintype.card_pos
  have mean : ρ.avg Z v - v = (Fintype.card Z : ℝ)⁻¹ • ∑ g : Z, (ρ g v - v) := by
    rw [Finset.sum_sub_distrib, smul_sub, ρ.avg_apply, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, Finset.card_univ,
      inv_smul_smul₀ pos.ne']
  rw [norm_sub_rev, mean, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ pos]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun (g : Z) _ => h g g.2).trans (by simp))

/-- `Y` is a contraction, and the part of its output outside the range of `P` is smaller still, by the factor `θ`. -/
def Squeezes (Y P : Module.End ℝ E) (θ : ℝ) : Prop := ∀ u, θ ^ 2 * ‖P (Y u)‖ ^ 2 + ‖Y u - P (Y u)‖ ^ 2 ≤ θ ^ 2 * ‖u‖ ^ 2

/-- The factor for four subgroups that generate a group of order at most `N`. -/
def localFactor (N : ℕ) : ℝ := √((8 * N) ^ 2 / ((8 * N) ^ 2 + 1))

theorem localFactor_pos {N : ℕ} (h : 0 < N) : 0 < localFactor N := Real.sqrt_pos.2 (by positivity)

theorem localFactor_lt_one (N : ℕ) : localFactor N < 1 := by
  rw [localFactor, Real.sqrt_lt' one_pos, one_pow, div_lt_one (by positivity)]
  exact lt_add_one _

/-- **The local gap.** -/
theorem sweep_squeezes {Xs : List (Subgroup G)} {Z U : Subgroup G} {N : ℕ} (four : Xs.length = 4)
    (inside : ∀ X ∈ Xs, X ≤ U) (small : Nat.card U ≤ N) (generate : Z ≤ ⨆ X ∈ Xs, X) :
    Squeezes (sweep ρ Xs) (ρ.avg Z) (localFactor N) := fun u => by
  set v := sweep ρ Xs u
  obtain ⟨δ, hδ, loss⟩ : ∃ δ : ℝ, 0 ≤ δ ∧ δ ^ 2 = ‖u‖ ^ 2 - ‖v‖ ^ 2 :=
    ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt (sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) (norm_sweep_le ρ Xs u) 2))⟩
  let S : Set G := {g | ∃ X ∈ Xs, g ∈ X}
  have generators : ∀ g ∈ S, ‖ρ g v - v‖ ≤ 8 * δ := fun g ⟨X, hX, hg⟩ => by
    obtain ⟨v', fixed, near⟩ := sweep_near_fixed ρ hδ loss.ge X hX
    refine (norm_sub_le_norm_sub_add_norm_sub _ (ρ g v') v).trans ?_
    rw [← map_sub, ρ.norm_map, fixed g hg, norm_sub_rev v']
    rw [four, Nat.cast_ofNat] at near
    linarith
  have within : Subgroup.closure S ≤ U := (Subgroup.closure_le U).2 fun g ⟨X, hX, hg⟩ => inside X hX hg
  have order : Nat.card (Subgroup.closure S) ≤ N := (Subgroup.card_le_of_le within).trans small
  have generated : Z ≤ Subgroup.closure S :=
    generate.trans (iSup₂_le fun X hX g hg => Subgroup.subset_closure ⟨X, hX, hg⟩)
  have unmixed : ‖v - ρ.avg Z v‖ ≤ N * (8 * δ) := norm_sub_avg_le ρ fun g hg =>
    (moves_little ρ (by positivity) generators g (generated hg)).trans (by gcongr)
  have squared : ‖v - ρ.avg Z v‖ ^ 2 ≤ (8 * N) ^ 2 * (‖u‖ ^ 2 - ‖v‖ ^ 2) :=
    (pow_le_pow_left₀ (norm_nonneg _) unmixed 2).trans_eq (by rw [← loss]; ring)
  rw [localFactor, Real.sq_sqrt (by positivity), ← le_sub_iff_add_le', ← mul_sub, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  rw [(ρ.isProjection Z).sq_norm_sub] at squared ⊢
  linarith

end OptimalRounds.Sparse
