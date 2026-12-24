import FoldTower.LineTables
import FoldTower.LinedWordPair
/-! Proof of `johnson_count`. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace FoldTowerTests
open PolyMultLevels
variable {B F : Type} [Field B] [Field F] [Algebra B F] [Fintype F]

/-- An extension field with as many independent elements as a column has entries. -/
lemma big_field (F : Type) [Field F] [Fintype F] (h : ℕ) : ∃ (K : Type) (_ : Field K) (_ : Fintype K)
    (_ : Algebra F K) (p : ℕ) (_ : Fact p.Prime) (_ : CharP K p) (θ : (Fin h → Bool) → K),
    LinearIndependent F θ := by
  obtain ⟨p, hp⟩ := CharP.exists F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have : NeZero (Fintype.card (Fin h → Bool)) := ⟨Fintype.card_ne_zero⟩
  let K := FiniteField.Extension F p (Fintype.card (Fin h → Bool))
  exact ⟨K, inferInstance, Fintype.ofFinite K, inferInstance, p, inferInstance,
    charP_of_injective_algebraMap (algebraMap F K).injective p, _,
    ((finBasisOfFinrankEq F K (FiniteField.finrank_extension F p _)).reindex
      (Fintype.equivFin _).symm).linearIndependent⟩

namespace Code
variable (c : Code B F) {h τ a ω d₁ d₂ : ℕ}

/-- Interpolation on `k` points. -/
lemma interp_tab (U : c.Oracle h) {J : Finset c.Dom} (hJ : #J = c.k) : ∃ l, J ⊆ c.fit l U := by
  have inj : Set.InjOn (fun x : c.Dom => algebraMap B F x) J :=
    ((algebraMap B F).injective.comp Subtype.val_injective).injOn
  choose l hl using fun b => c.poly_surj (hJ ▸ Lagrange.degree_interpolate_lt (fun x => U x b) inj)
  refine ⟨l, fun x hx => c.mem_fit.2 (funext fun b => ?_)⟩
  simp only [col, ev, hl]
  exact Lagrange.eval_interpolate_at_node _ inj hx

/-- All tables that fit on a set of `k` points or more lie on one line. -/
lemma line_of_set (U : c.Oracle (h + 1)) {I : Finset c.Dom} (hI : c.k ≤ #I) :
    ∃ l, ∀ y g, I ⊆ c.fit g (c.foldO y U) → g = fold c.lag y l := by
  obtain ⟨J, hJ, cJ⟩ := exists_subset_card_eq hI
  obtain ⟨l, hl⟩ := c.interp_tab U cJ
  exact ⟨l, fun y g hg => c.tab_eq cJ.ge fun x hx =>
    (c.mem_fit.1 (hg (hJ hx))).trans (c.mem_fit.1 (c.fit_fold y l U (hl hx))).symm⟩

theorem johnson_count (hs : Star c.n c.k a ω d₁ d₂) (hk : c.k ≤ a) (U : c.Oracle (h + 1))
    (z : c.Pts τ (h + 1)) : c.Lined a d₁ (N0 c.n c.k a d₁ d₂) U z := by
  intro v s
  obtain ⟨K, _, _, _, p, _, _, θ, hθ⟩ := big_field F h
  have k2 := c.two; have kn := c.lt
  let φ := Fintype.linearCombination F θ
  have hφ : Function.Injective φ := hθ.fintypeLinearCombination_injective
  let w : c.Dom → K := fun x => algebraMap F K (algebraMap B F x)
  obtain ⟨L, E, h1, h2, h3, h4⟩ := CorrAgreeCount.lined_pair (w := w) (f := fun x => φ (lo (U x)))
    (g := fun x => φ (slope c.lag (U x))) (D := c.k - 1) (A := a)
    ((algebraMap F K).injective.comp ((algebraMap B F).injective.comp Subtype.val_injective))
    (by omega) (by rw [Fintype.card_coe]; omega) p ω d₁ d₂ hs.2.1 (by rw [Fintype.card_coe]; exact hs.2.2.2.2.2)
  choose! ln hln using fun I (hI : c.k ≤ #I) => c.line_of_set U hI
  refine ⟨L.image ln, ({y | algebraMap F K y ∈ E} : Finset F), card_image_le.trans h1, ?_, fun y hy g hg => ?_⟩
  · refine (card_le_card_of_injOn (algebraMap F K) (fun y hy => by simpa using hy)
      (algebraMap F K).injective.injOn).trans ?_
    unfold N0
    rw [add_comm, ← Nat.add_mul_div_right _ _ (by omega), Nat.le_div_iff_mul_le (by omega)]
    refine h3.trans (le_of_eq ?_)
    rw [CorrAgreeCount.c1, Fintype.card_coe]; ring
  let P : K[X] := ∑ b, C (θ b) * (c.poly (g b)).map (algebraMap F K)
  have key : ∀ x, P.eval (w x) = φ (lo (U x)) + algebraMap F K y * φ (slope c.lag (U x)) ↔
      x ∈ c.fit g (c.foldO y U) := fun x => by
    have : P.eval (w x) = φ (c.col g x) := by
      simp only [P, w, φ, eval_finsetSum, eval_mul, eval_C, eval_map_algebraMap, aeval_algebraMap_apply,
        Fintype.linearCombination_apply, col, ev, Algebra.smul_def, coe_aeval_eq_eval]
      exact sum_congr rfl fun _ _ => mul_comm _ _
    rw [this, ← Algebra.smul_def, ← map_smul, ← map_add, hφ.eq_iff, mem_fit]; rfl
  obtain ⟨I, hI, hf⟩ := h4 (algebraMap F K y) (by simpa using hy) P ⟨natDegree_sum_le_of_forall_le _ _ fun b _ =>
    (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (by
      rcases (deg_lt_iff _ _).1 (c.poly_deg (g b)) with e | e
      · simp [e]
      · omega)), hg.1.trans (card_le_card fun x hx => mem_filter.2 ⟨mem_univ _, (key x).2 hx⟩)⟩ trivial
  exact ⟨_, mem_image_of_mem _ hI, hln I (by have := h2 I hI; omega) y g fun x hx => (key x).1 (hf x hx)⟩

lemma allLined_of {P : ℕ → ℕ → Prop} (H : ∀ h (U : c.Oracle (h + 1)) (z : c.Pts τ (h + 1)),
    ∃ lam D, P lam D ∧ c.Lined a lam D U z) :
    ∀ {h : ℕ} (U : c.Oracle h) (z : c.Pts τ h), c.AllLined a P 0 U z
  | 0, _, _ => trivial
  | _ + 1, U, z => ⟨H _ U z, fun _ => False, (Pr_false fun _ h => h).le, fun _ _ => allLined_of H _ _⟩

theorem allLined_count (hs : Star c.n c.k a ω d₁ d₂) (hk : c.k ≤ a) (U : c.Oracle h) (z : c.Pts τ h) :
    c.AllLined a (fun lam D => lam = d₁ ∧ D = N0 c.n c.k a d₁ d₂) 0 U z :=
  c.allLined_of (fun _ U z => ⟨_, _, ⟨rfl, rfl⟩, c.johnson_count hs hk U z⟩) U z
end Code

lemma N0_le {n k a : ℕ} (d₁ d₂ : ℕ) (h1 : 1 ≤ k) (hk : k ≤ a) (ha : a ≤ n) : (N0 n k a d₁ d₂ : ℝ) ≤
    2 * d₁ * d₂ + d₁ * (1 + 4 * (k - 1) * d₂) * ((n - (k - 1)) / (a - (k - 1))) := by
  unfold N0
  rw [Nat.cast_add, ← mul_div_assoc]
  refine add_le_add (by push_cast; rfl) (Nat.cast_div_le.trans (le_of_eq ?_))
  push_cast [Nat.cast_sub (show k - 1 ≤ n by omega), Nat.cast_sub (show k - 1 ≤ a by omega), Nat.cast_sub h1]
  rfl
end FoldTowerTests
