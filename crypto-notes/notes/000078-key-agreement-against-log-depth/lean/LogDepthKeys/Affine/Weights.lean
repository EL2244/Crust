import LogDepthKeys.Basic
import LogDepthKeys.Affine.Encoder
import LogDepthKeys.Programs.LinearSystems
import LogDepthKeys.Programs.Evaluation
import Shared.LinearAlgebra.Subspaces

/-!
# Each old label is a weighted sum of the new labels

This is the last claim of Lemma 11.2. Weights can be found for any private replacement: at each state they solve a
linear system whose entries are labels, and such a system can be solved in depth `log²` of its size. We do this for one
block of variables, where the paper follows the weights through Section 10. For all blocks together the system would be
too large, so their weights are multiplied as matrices, as in the paper.
-/

noncomputable section

namespace LogDepthKeys

open Complexity Finset Matrix

variable {Y ι ι' κ μ τ : Type} [Fintype κ] [Fintype μ] {A A' : Set (Y → F2)} {n d d' k : ℕ} {ψ : ι → Y → F2}
  {φ : κ → Y → F2} {θ : μ → Y → F2}

/-- One label of each `ψ i` can be privately replaced by one label of each `φ j`, so that each old label is a weighted
sum of the new labels. The weights have depth `d` in `A`. -/
def Weighted (A : Set (Y → F2)) (d : ℕ) (ψ : ι → Y → F2) (φ : κ → Y → F2) : Prop :=
  ∃ R : Replacement (fun i => label (ψ i)) fun j => label (φ j), ∀ i, ∃ W : κ → Y → F2,
    (∀ j, HasDepth A d (W j)) ∧ ∀ a b, R.rel a b → ∀ y, a i y = ∑ j, W j y * b j y

/-! ## The rules of Lemma 7.5, with weights -/

/-- Weights on a part of a list are extended by zeros. -/
theorem exists_extended_weights {e : κ → μ} (he : e.Injective) {W : κ → Y → F2} (h : ∀ j, HasDepth A d (W j)) :
    ∃ W' : μ → Y → F2, (∀ l, HasDepth A d (W' l)) ∧ ∀ y (v : μ → F2), ∑ j, W j y * v (e j) = ∑ l, W' l y * v l := by
  refine ⟨Function.extend e W 0, fun l => ?_, fun y v => Fintype.sum_of_injective e he _ _
    (fun l hl => by simp [Function.extend_apply' _ _ l hl]) fun j => by rw [he.extend_apply]⟩
  classical
  rw [Function.extend_def]
  split_ifs
  exacts [h _, .const 0]

namespace Weighted

theorem refl : Weighted A d φ φ := by
  classical
  exact ⟨.pad (.refl κ) fun _ => le_rfl, fun i => ⟨fun j _ => if j = i then 1 else 0, fun _ => .const _,
    fun a b related y => by simp [← related.2.2 i]⟩⟩

theorem mono (h : Weighted A d ψ φ) (hA : ∀ f ∈ A, HasDepth A' k f) (hd : k + d ≤ d') : Weighted A' d' ψ φ :=
  h.imp fun _ weights i => (weights i).imp fun _ => And.imp_left fun shallow j => ((shallow j).trans hA).mono hd

/-- Padding, of the old list and of the new. -/
theorem pad {ψ' : ι' → Y → F2} (h : Weighted A d ψ φ) (e : ι' ↪ ι) (e' : κ ↪ μ) (he : ∀ i, ψ (e i) = ψ' i)
    (he' : ∀ j, θ (e' j) = φ j) : Weighted A d ψ' θ := by
  obtain ⟨R, weights⟩ := h
  refine ⟨.trans (.pad e fun i => (congrArg label (he i)).ge) (R.trans (.pad e' fun j => (congrArg label (he' j)).ge)),
    fun i => ?_⟩
  obtain ⟨W, shallow, sum⟩ := weights (e i)
  obtain ⟨W', shallow', same⟩ := exists_extended_weights e'.injective shallow
  refine ⟨W', shallow', ?_⟩
  rintro a' b' ⟨a, ⟨-, -, old⟩, b, related, -, -, new⟩ y
  simp only [← old, sum a b related, ← same y (b' · y), new]

/-- Concatenation. -/
theorem pi [Fintype τ] {ψ : τ → ι → Y → F2} {φ : τ → κ → Y → F2} (h : ∀ t, Weighted A d (ψ t) (φ t)) :
    Weighted A d (fun p : τ × ι => ψ p.1 p.2) fun p : τ × κ => φ p.1 p.2 := by
  choose R W shallow sum using h
  refine ⟨.pi R, fun (t, i) => ?_⟩
  obtain ⟨W', shallow', same⟩ := exists_extended_weights (Prod.mk_right_injective t) (shallow t i)
  exact ⟨W', shallow', fun a b related y => (sum t i _ _ (related t) y).trans (same y (b · y))⟩

/-- Composition. The matrices of the weights are multiplied. -/
theorem trans (h : Weighted A d ψ φ) (h' : Weighted A d φ θ) (hκ : Fintype.card κ ≤ 2 ^ k) :
    Weighted A (d + 1 + k) ψ θ := by
  choose R W shallow sum using h
  choose R' W' shallow' sum' using h'
  refine ⟨R.trans R', fun i => ⟨_, fun l => .sum_univ hκ fun j => (shallow i j).mul (shallow' j l), ?_⟩⟩
  rintro a c ⟨b, related, related'⟩ y
  simp only [sum i a b related, sum' _ b c related', mul_sum, sum_mul, mul_assoc]
  exact sum_comm

end Weighted

/-! ## Solving for the weights -/

theorem HasDepth.of_mem_label {ψ a : Y → F2} (h : HasDepth A d ψ) (ha : a ∈ label ψ) : HasDepth A (d + 1) a :=
  let ⟨α, β, e⟩ := mem_label.1 ha
  ((h.const_mul α).add (.const β)).congr e

/-- A replacement of labels by labels is spanned by two related choices for each label. -/
theorem Replacement.exists_spanning [Fintype ι] (R : Replacement (fun i => label (ψ i)) fun j => label (φ j)) :
    ∃ m ≤ Fintype.card ι * 2 + Fintype.card κ * 2, ∃ (a : Fin m → ι → Y → F2) (b : Fin m → κ → Y → F2),
      (∀ e, R.rel (a e) (b e)) ∧ ∀ a' b', R.rel a' b' ↔ ∃ u : Str m, ∑ e, u e • a e = a' ∧ ∑ e, u e • b e = b' := by
  obtain ⟨E, hE⟩ := R.exists_encoder (labelMap ψ) labelMap_mem
  let old := labelMap ψ ∘ₗ LinearMap.fst F2 _ (κ → F2 × F2)
  let new := labelMap φ ∘ₗ E
  have related (v) : R.rel (old v) (new v) := hE.rel v.1 v.2
  let basis := Module.finBasis F2 ((ι → F2 × F2) × (κ → F2 × F2))
  refine ⟨_, by simp [Module.finrank_prod, Module.finrank_pi_fintype], fun e => old (basis e), fun e => new (basis e),
    fun _ => related _, fun a b => ?_⟩
  simp only [← map_smul, ← map_sum]
  refine ⟨fun h => ?_, fun ⟨u, ha, hb⟩ => ha ▸ hb ▸ related _⟩
  obtain ⟨pairs, rfl⟩ := exists_labelMap_eq (R.mem_old h)
  obtain ⟨r, rfl⟩ := (hE pairs b).1 h
  exact ⟨basis.repr (pairs, r), by rw [basis.sum_repr]; exact ⟨rfl, rfl⟩⟩

/-- In any replacement of at most `2 ^ n` labels by as many, the weights have depth `O(n²)`. -/
theorem Replaceable.weighted [Fintype ι] (h : Replaceable ψ φ) (hn : 1 ≤ n) (hι : Fintype.card ι ≤ 2 ^ n)
    (hκ : Fintype.card κ ≤ 2 ^ n) (hψ : ∀ i, HasDepth A n (ψ i)) (hφ : ∀ j, HasDepth A n (φ j)) :
    Weighted A ((300 * n) ^ 2) ψ φ := by
  obtain ⟨R⟩ := h
  refine ⟨R, fun i => ?_⟩
  obtain ⟨m, hm, a, b, related, spans⟩ := R.exists_spanning
  have room : 2 ^ n * 2 ^ 2 < 2 ^ (4 * n) := (pow_add ..).ge.trans_lt (Nat.pow_lt_pow_right one_lt_two (by omega))
  -- One equation for each of the spanning choices.
  let Φ (y : Y) : Matrix (Fin m) κ F2 := .of fun e j => b e j y
  have old (u : Str m) (y) : (∑ e, u e • a e) i y = u ⬝ᵥ fun e => a e i y := by simp [Finset.sum_apply, dotProduct]
  have new (u : Str m) (j y) : (∑ e, u e • b e) j y = (u ᵥ* Φ y) j := by
    simp [Finset.sum_apply, vecMul, dotProduct, Φ]
  obtain ⟨W, programs, solves⟩ := LinearSystem.exists_solution (S := {f | HasDepth A (n + 1) f}) (m := 2 ^ (4 * n))
    (Φ := Φ) (t := fun y e => a e i y) (by rw [Fintype.card_fin]; omega) (by omega)
    (fun e j => (hφ j).of_mem_label (R.mem_new (related e) j)) fun e => (hψ i).of_mem_label (R.mem_old (related e) i)
  refine ⟨fun j y => W y j, fun j => ?_, fun a' b' h y => ?_⟩
  · have size : 144 * (2 ^ (4 * n)) ^ 13 ≤ 2 ^ (60 * n) := Size.mul (a := 8) (by norm_num) (pow_mul ..).ge (by omega)
    refine (((((programs j).mono size).circ (by omega)).hasDepth rfl).trans fun _ h => h).mono ?_
    linarith [Nat.le_self_pow two_ne_zero n]
  · -- The system is solvable because the new labels determine the old ones.
    have solved := solves y <| (exists_mulVec_eq_iff _ _).2 fun u hu => (old u y).symm.trans <|
      R.correct ((spans _ _).2 ⟨u, rfl, rfl⟩) y (fun j => (new u j y).trans (congrFun hu j)) i
    obtain ⟨u, rfl, rfl⟩ := (spans a' b').1 h
    rw [old, ← solved, dotProduct_mulVec, dotProduct_comm]
    simp only [new, dotProduct]

end LogDepthKeys
