import Vrf.Vole.Count.Proof.Leaf
import Common.Tools.Product
/-! # Bad salts: all leaf hashes under a salt as one answer -/
noncomputable section
namespace Vrf.Vole.Count
open Classical Common Qrom Function Gadget Shape Common.Subgaussian
open scoped ENNReal
variable {Ω α : Type} {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)}

theorem pi_unif' {κ : Type} [Fintype κ] (B : κ → Type) [∀ k, Fintype (B k)] [∀ k, Nonempty (B k)] :
    pi (fun k => unif (B k)) = unif (∀ k, B k) := by
  ext y
  simp only [pi_apply, PMF.uniformOfFintype_apply, Fintype.card_pi, Nat.cast_prod]
  exact (ENNReal.prod_inv_distrib fun _ _ _ _ _ => .inr (by simp)).symm
theorem unif_fst (A B : Type) [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] : (unif (A × B)).map Prod.fst = unif A :=
  ext_mean fun g => by rw [mean_map, mean_unif_prod]; simp
/-- One coordinate of a uniform family is uniform. -/
theorem mean_coord {κ : Type} [Fintype κ] {B : κ → Type} [∀ k, Fintype (B k)] [∀ k, Nonempty (B k)] (i : κ) (F : B i → ℝ≥0∞) :
    mean (unif (∀ k, B k)) (fun h => F (h i)) = mean (unif (B i)) F := by
  have := mean_unif_congr (Equiv.piSplitAt i B) fun x => F x.1
  rw [mean_unif_prod] at this
  simpa using this

/-- All leaf answers under one salt. -/
abbrev Block (S : Shape) := (x : (Σ i, Idx (S.n i)) × S.Seed) → S.Tape x.1.1
abbrev blockList (c : X.Salt × Block S) : List (Σ z : Pt R X, z.Ans) :=
  (Finset.univ.toList (α := (Σ i, Idx (S.n i)) × S.Seed)).map fun x => ⟨.leaf c.1 _ x.1.2 x.2, c.2 x⟩
theorem mem_block {c : X.Salt × Block S} {z : Pt R X} : z ∈ keys (blockList c) ↔ ∃ x, Spot.pt (c.1, x) = z := by
  simp [keys, Spot.pt]
theorem block_share (σ : X.Salt) (F : S.Leaves (S.Seed → S.Com) → ℝ≥0∞) :
    ∑' u : Block S, chance Pt.law (blockList (R := R) (σ, u)) * F (fun i j s => (u (⟨i, j⟩, s)).1) =
      mean (unif (S.Leaves (S.Seed → S.Com))) F := by
  let e : ((Σ i, Idx (S.n i)) × S.Seed → S.Com) ≃ S.Leaves (S.Seed → S.Com) :=
    ⟨fun h i j s => h (⟨i, j⟩, s), fun h x => h _ x.1.2 x.2, fun _ => rfl, fun _ => rfl⟩
  have h : unif ((Σ i, Idx (S.n i)) × S.Seed → S.Com) = pi fun _ => unif S.Com := by
    convert (pi_unif' fun _ : (Σ i, Idx (S.n i)) × S.Seed => S.Com).symm
  rw [← mean_unif_congr e, h]
  have : (fun x : (Σ i, Idx (S.n i)) × S.Seed => unif S.Com) = fun x => (unif (S.Tape x.1.1)).map Prod.fst :=
    funext fun x => (unif_fst _ _).symm
  rw [this, pi_map, mean_map]
  refine tsum_congr fun u => congrArg (· * _) ?_
  simp only [chance, List.map_map, pi_apply]
  exact Finset.prod_map_toList _ _

variable {τ : PMF Ω} {tab : Ω → Tab R X} {put o}
theorem salt_serves (f : Fresh τ tab put Pt.law o) (lo : ∀ z, isLeaf z → o z) {bad} (salt : α → X.Salt) {ε : ℝ}
    (inv : ∀ g g' σ h, (∀ z, ¬ isLeaf z → g z = g' z) → bad g' σ h → bad g σ h)
    (rare : ∀ g σ, mean (unif (S.Leaves (S.Seed → S.Com))) (fun h => ind (bad g σ h)) ≤ .ofReal ε) :
    Serves (saltPlanting tab put bad salt) τ tab (fun w y => bad (tab w) (salt y) (leafCom (tab w) (salt y))) isLeaf ε ε := by
  have lf : ∀ i : X.Salt × Block S, ∀ z ∈ keys (blockList (R := R) i), isLeaf z := fun i z hz => by
    obtain ⟨x, rfl⟩ := mem_block.1 hz; rfl
  have c := fun i z hz => lo z (lf i z hz)
  have one : ∀ (g : Tab R X) (P : X.Salt × Block S → Prop) σ, (∀ i, P i → i.1 = σ) → ∑' i : X.Salt × Block S,
      1 * chance Pt.law (blockList (R := R) i) * ind ((bad g i.1 fun a j s => (i.2 (⟨a, j⟩, s)).1) ∧ P i) ≤ .ofReal ε := by
    intro g P σ hP
    rw [ENNReal.tsum_prod', tsum_eq_single σ fun σ' n => by
      simp only [ENNReal.tsum_eq_zero]; exact fun u => by rw [ind_neg fun h => n (hP _ h.2), mul_zero]]
    refine le_trans (ENNReal.tsum_le_tsum fun u => ?_) ((block_share (R := R) σ _).le.trans (rare g σ))
    rw [one_mul]
    exact mul_le_mul_right (ind_mono And.left) _
  refine ⟨writes_covers f c fun u y hw => ⟨{(salt y, fun x => tab u (.leaf (salt y) _ x.1.2 x.2))}, by simp, fun i hi => ?_⟩,
    fun w z hz => writes_off f c w fun i h => hz (lf i z h), fun w z => ?_,
    fun w y => (writes_heap w y).le.trans (one _ _ (salt y) fun _ h => h.symm)⟩
  · obtain rfl := Finset.mem_singleton.1 hi
    refine ⟨?_, fun e he => ?_, fun g h => ⟨inv _ _ _ _ (fun z hz => h z fun m => hz (lf _ z m)) hw, rfl⟩⟩
    · rw [keys, List.map_map]
      exact (Finset.nodup_toList _).map fun x x' e => (Prod.ext_iff.1 (Spot.pt_inj (a₁ := (_, x)) (a₂ := (_, x')) e)).2
    · obtain ⟨x, -, rfl⟩ := List.mem_map.1 he
      rfl
  · by_cases h : ∃ x : Spot X, x.pt = z
    · obtain ⟨x, rfl⟩ := h
      refine (writes_load f c w _).trans (one _ _ x.1 fun i hi => ?_)
      obtain ⟨x', e⟩ := mem_block.1 hi
      exact congrArg Prod.fst (Spot.pt_inj e)
    · exact (writes_off f c w fun i m => h ((mem_block.1 m).elim fun x e => ⟨_, e⟩)).le.trans zero_le
end Vrf.Vole.Count
