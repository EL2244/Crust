import OptimalRounds.Sparse.ThreeRounds.GiantSet
import OptimalRounds.Sparse.ThreeRounds.Patches
import OptimalRounds.Sparse.ThreeRounds.Truncation

/-!
# Four layers of keys mix almost every patch (Steps 2 to 4 of Lemma 12.7)

Up to rounds without keys, three rounds average over four groups of keys in turn. This product is the paper's `Y`. The
factors of the four groups inside a ball generate its alternating group, and `Y` contains their product `Y_e` as a
factor, for many disjoint balls at once. So the part of `Y f` that is unmixed on `j` far-apart patches is exponentially
small in `j`.
-/

noncomputable section
namespace OptimalRounds.Sparse
open Equiv Finset ColumnGraph AESIndependence
open Subgroup (normalizer)

variable {Pos W E : Type} [DecidableEq Pos] {K K' : Finset Pos} {X X' : Subgroup (Perm (Pos → W))}
  {layers : List (Subgroup (Perm (Pos → W)))}

/-- The factors of the groups on the words in `K`. -/
def factorsOn (layers : List (Subgroup (Perm (Pos → W)))) (K : Finset Pos) := layers.map (· ⊓ supportedOn W K)

/-- The group that these factors generate. -/
def generatedOn (layers : List (Subgroup (Perm (Pos → W)))) (K : Finset Pos) := ⨆ X ∈ factorsOn layers K, X

theorem factorsOn_le : ∀ X ∈ factorsOn layers K, X ≤ supportedOn W K := List.forall_mem_map.2 fun _ _ => inf_le_right

theorem le_generatedOn (mem : X ∈ layers) : X ⊓ supportedOn W K ≤ generatedOn layers K :=
  le_iSup₂_of_le (X ⊓ supportedOn W K) (List.mem_map.2 ⟨X, mem, rfl⟩) le_rfl

theorem generatedOn_mono (sub : K ⊆ K') : generatedOn layers K ≤ generatedOn layers K' :=
  iSup₂_le (List.forall_mem_map.2 fun _ mem => (inf_le_inf_left _ (supportedOn_mono sub)).trans (le_generatedOn mem))

theorem normalizes_of_disjoint (apart : Disjoint K K') (hX : X ≤ supportedOn W K) (hX' : X' ≤ supportedOn W K') :
    X' ≤ normalizer X := fun _ hg =>
  Subgroup.centralizer_le_normalizer _ fun _ hx => commute_of_disjoint apart (hX hx) (hX' hg)

variable [Fintype Pos] {m a σ r : ℕ} {H : ColumnGraph Pos m a} {A B : Finset (Fin m)}

/-- The group `X` is a product over the input columns. -/
def IsProductOver (H : ColumnGraph Pos m a) (X : Subgroup (Perm (Pos → W))) : Prop :=
  ∀ A B, X ⊓ supportedOn W (H.words (A ∪ B)) = X ⊓ supportedOn W (H.words A) ⊔ X ⊓ supportedOn W (H.words B)

/-- What is used of the four groups of keys. They are listed from the last to the first. -/
structure FourLayers (H : ColumnGraph Pos m a) (layers : List (Subgroup (Perm (Pos → W)))) : Prop where
  four : layers.length = 4
  /-- All but the first are products over the input columns. -/
  splits : ∀ X ∈ layers.dropLast, IsProductOver H X
  /-- On an input column they generate its alternating group, -/
  inputs : ∀ c, altOn W (H.words {c}) ≤ generatedOn layers (H.words {c})
  /-- and likewise on an output column. -/
  outputs : ∀ c, altOn W (H.reverse.words {c}) ≤ generatedOn layers (H.reverse.words {c})

variable [Fintype W] [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ρ : OrthRep (Perm (Pos → W)) E)

theorem commute_avg (apart : Disjoint K K') (hX : X ≤ supportedOn W K) (hX' : X' ≤ supportedOn W K') :
    Commute (ρ.avg X) (ρ.avg X') :=
  LinearMap.ext (ρ.avg_comm (normalizes_of_disjoint apart hX hX'))

theorem commute_sweep {T : Module.End ℝ E} (h : ∀ X ≤ supportedOn W K, Commute T (ρ.avg X)) :
    Commute T (sweep ρ (factorsOn layers K)) :=
  Commute.list_prod_right _ _ (List.forall_mem_map.2 fun X mem => h X (factorsOn_le X mem))

/-- The paper's `Y_e`: the part of `Y` on the input columns in `A`. -/
abbrev localSweep (H : ColumnGraph Pos m a) (layers : List (Subgroup (Perm (Pos → W)))) (A : Finset (Fin m)) :=
  sweep ρ (factorsOn layers (H.words A))

/-- **Step 3.** The part on a disjoint union is the product of the two parts, after a contraction. -/
theorem localSweep_union (splits : ∀ X ∈ layers.dropLast, IsProductOver H X) (apart : Disjoint A B) (u : E) :
    ∃ u', ‖u'‖ ≤ ‖u‖ ∧ localSweep ρ H layers (A ∪ B) u = localSweep ρ H layers A (localSweep ρ H layers B u') := by
  induction layers with
  | nil => exact ⟨u, le_rfl, rfl⟩
  | cons X earlier ih =>
    by_cases first : earlier = []
    · subst first
      have part {C} (sub : C ⊆ A ∪ B) := inf_le_inf_left X (supportedOn_mono (W := W) (words_mono (H := H) sub))
      refine ⟨localSweep ρ H [X] (A ∪ B) u, norm_sweep_le ρ _ u, ?_⟩
      simp only [localSweep, factorsOn, List.map_cons, List.map_nil, sweep_cons, sweep_nil]
      rw [ρ.avg_avg_of_le (part subset_union_right), ρ.avg_avg_of_le (part subset_union_left)]
    · rw [List.dropLast_cons_of_ne_nil first, List.forall_mem_cons] at splits
      obtain ⟨u', short, factors⟩ := ih splits.2
      refine ⟨u', short, ?_⟩
      change ρ.avg (X ⊓ _) (localSweep ρ H earlier (A ∪ B) u) = _
      rw [factors, splits.1, ρ.avg_sup (normalizes_of_disjoint (disjoint_words apart) inf_le_right inf_le_right)]
      exact congrArg _ (LinearMap.congr_fun
        (commute_sweep ρ fun _ => commute_avg ρ (disjoint_words apart.symm) inf_le_right) _)

theorem localSweep_family (splits : ∀ X ∈ layers.dropLast, IsProductOver H X) {family : List (Fin m)}
    (far : family.Pairwise fun c c' => c' ∉ H.ball (2 * r) c) (inside : ∀ c ∈ family, H.ball r c ⊆ A) (u : E) :
    ∃ u', ‖u'‖ ≤ ‖u‖ ∧
      localSweep ρ H layers A u = (family.map fun c => localSweep ρ H layers (H.ball r c)).prod u' := by
  induction far generalizing A u with
  | nil => exact ⟨_, norm_sweep_le ρ _ u, rfl⟩
  | @cons c family head _ ih =>
    rw [List.forall_mem_cons] at inside
    obtain ⟨u₁, short₁, first⟩ := localSweep_union ρ splits (disjoint_sdiff (s := H.ball r c) (t := A)) u
    obtain ⟨u₂, short₂, others⟩ :=
      ih (fun c' hc' => subset_sdiff.2 ⟨inside.2 c' hc', (disjoint_ball (head c' hc')).symm⟩) u₁
    rw [union_sdiff_of_subset inside.1, others] at first
    exact ⟨u₂, short₂.trans short₁, first⟩

/-- The paper's `θ`, for words with `q` values, columns of `a` words and balls of radius `r`. -/
def ballFactor (q a r : ℕ) : ℝ := localFactor (q ^ (a * (a ^ 2) ^ r)).factorial

theorem ballFactor_pos {q : ℕ} : 0 < ballFactor q a r := localFactor_pos (Nat.factorial_pos _)

/-- The projection onto the functions that are mixed on the patch of `c`. -/
abbrev Patches.mix (P : Patches H σ r) (c : Fin m) : Module.End ℝ E := ρ.avg (altOn W (P.patch c))

variable [DecidableEq W] [Nonempty W] [NeZero a]

/-- **Step 2.** The keys inside a ball squeeze what is not mixed on its patch. -/
theorem FourLayers.squeezes (keys : FourLayers H layers) (five : 5 ≤ Fintype.card W) (P : Patches H σ r) (c : Fin m) :
    Squeezes (localSweep ρ H layers (H.ball r c)) (P.mix ρ c) (ballFactor (Fintype.card W) a r) := by
  refine sweep_squeezes ρ ((List.length_map _).trans keys.four) factorsOn_le
    ((card_supportedOn_le _).trans (Nat.factorial_le (Nat.pow_le_pow_right Fintype.card_pos ?_))) ?_
  · exact card_words.trans_le (Nat.mul_le_mul_left a card_ball_le)
  · exact (altOn_mono (P.within c)).trans (altOn_ball_le five
      (fun d sub => (keys.inputs d).trans (generatedOn_mono sub))
      fun d sub => (keys.outputs d).trans (generatedOn_mono sub))

/-- **Step 4.** Up to an error `θ ^ j`, the output of the four layers is unmixed on fewer than `j` patches of a
family. -/
theorem FourLayers.mostly_mixed (keys : FourLayers H layers) (five : 5 ≤ Fintype.card W) (P : Patches H σ r)
    {family : List (Fin m)} (far : family.Pairwise fun c c' => c' ∉ H.ball (2 * r) c) (j : ℕ) (f : E) :
    ‖sweep ρ layers f - truncation (P.mix ρ) family j (sweep ρ layers f)‖ ≤
      ballFactor (Fintype.card W) a r ^ j * ‖f‖ := by
  obtain ⟨u, short, factors⟩ := localSweep_family ρ keys.splits far (fun _ _ => subset_univ _) f
  rw [show localSweep ρ H layers univ = sweep ρ layers by simp [localSweep, factorsOn]] at factors
  rw [factors]
  refine (norm_discarded_le ballFactor_pos.le (fun _ => ρ.isProjection _) (fun _ => norm_sweep_le ρ _)
    (keys.squeezes ρ five P) (far.imp fun {c c'} far => ?_) j u).trans
    (mul_le_mul_of_nonneg_left short (pow_nonneg ballFactor_pos.le j))
  have apart := disjoint_words (H := H) (disjoint_ball far)
  exact ⟨commute_avg ρ (P.disjoint far) altOn_le altOn_le,
    commute_sweep ρ fun _ => commute_avg ρ (apart.mono_left (P.within c)) altOn_le,
    commute_sweep ρ fun _ h => (commute_sweep ρ fun _ => commute_avg ρ apart.symm h).symm⟩

end OptimalRounds.Sparse
