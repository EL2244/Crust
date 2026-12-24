import Mathlib
import Foundations.Bits.Degree
import Foundations.Extra

/-! # Two overlapping views (Lemma 17.1)

A point consists of two sides (x, Y) and (x', Y'), where x is a vector and Y has a vector for each vector w. The left view
contains x, Y' and Y, except that x + x' has been added to Y x. The right view is its mirror image. Every function of
x + x' is a sum of two terms. One is affine in x' with coefficients of low degree in the left view, and the other is of the
mirror-image form. -/
open scoped Classical

noncomputable section
namespace NearLinearGoldreich.Views
open Finset Module Pke

/-- A point ((x, Y), (x', Y')). Its mirror image is `Prod.swap`. -/
abbrev Point (K : Type) : Type := ((K → F2) × ((K → F2) → K → F2)) × (K → F2) × ((K → F2) → K → F2)
abbrev View (K : Type) : Type := (K → F2) × ((K → F2) → K → F2) × ((K → F2) → K → F2)

variable {K : Type} [Fintype K] {d d' e e' : ℕ} {g g' : Point K → F2} {U U' : Submodule F2 (K → F2)}

/-- The left view. -/
def view (p : Point K) : View K := (p.1.1, fun w => p.1.2 w + if w = p.1.1 then p.1.1 + p.2.1 else 0, p.2.2)

/-- `h v x` is affine in x, with coefficients of degree at most d in the view v. -/
def IsTerm (d : ℕ) (h : View K → (K → F2) → F2) : Prop :=
  ∃ (a : View K → F2) (b : K → View K → F2), DegLE a d ∧ (∀ l, DegLE (b l) d) ∧ ∀ v x, h v x = a v + ∑ l, b l v * x l

/-- The paper's space 𝓜: a term in the left view and x', plus a term in the right view and x. -/
def TwoTerms (d : ℕ) (g : Point K → F2) : Prop :=
  ∃ h₁ h₀, IsTerm d h₁ ∧ IsTerm d h₀ ∧ ∀ p, g p = h₁ (view p) p.2.1 + h₀ (view p.swap) p.1.1

theorem IsTerm.add {h h' : View K → (K → F2) → F2} (t : IsTerm d h) (t' : IsTerm d h') : IsTerm d fun v x => h v x + h' v x := by
  obtain ⟨a, b, ha, hb, eq⟩ := t
  obtain ⟨a', b', ha', hb', eq'⟩ := t'
  refine ⟨_, _, ha.add ha', fun l => (hb l).add (hb' l), fun v x => ?_⟩
  simp only [eq, eq', add_mul, sum_add_distrib]
  ring

theorem IsTerm.mono {h : View K → (K → F2) → F2} (t : IsTerm d h) (le : d ≤ d') : IsTerm d' h :=
  let ⟨a, b, ha, hb, eq⟩ := t
  ⟨a, b, ha.mono le, fun l => (hb l).mono le, eq⟩

theorem IsTerm.of_view {a : View K → F2} (ha : DegLE a d) : IsTerm d fun v (_ : K → F2) => a v :=
  ⟨a, fun _ _ => 0, ha, fun _ => .const 0, by simp⟩

namespace TwoTerms

theorem add (t : TwoTerms d g) (t' : TwoTerms d g') : TwoTerms d fun p => g p + g' p := by
  obtain ⟨h₁, h₀, t₁, t₀, eq⟩ := t
  obtain ⟨h₁', h₀', t₁', t₀', eq'⟩ := t'
  exact ⟨_, _, t₁.add t₁', t₀.add t₀', fun p => by simp only [eq, eq']; ring⟩

theorem congr (t : TwoTerms d g) (le : d ≤ d') (e : ∀ p, g' p = g p) : TwoTerms d' g' :=
  let ⟨h₁, h₀, t₁, t₀, eq⟩ := t
  ⟨h₁, h₀, t₁.mono le, t₀.mono le, fun p => (e p).trans (eq p)⟩

theorem mirror (t : TwoTerms d g) : TwoTerms d fun p => g p.swap :=
  let ⟨h₁, h₀, t₁, t₀, eq⟩ := t
  ⟨h₀, h₁, t₀, t₁, fun p => (eq p.swap).trans (add_comm ..)⟩

theorem of_view {a : View K → F2} (ha : DegLE a d) : TwoTerms d fun p => a (view p) :=
  ⟨_, _, .of_view ha, .of_view (.const 0), fun _ => (add_zero _).symm⟩

theorem of_linear {a : View K → F2} (ha : DegLE a d) (L : (K → F2) →ₗ[F2] F2) : TwoTerms d fun p => a (view p) * L p.2.1 := by
  classical
  refine ⟨fun v x => a v * L x, _, ⟨fun _ => 0, fun l v => a v * L fun j => if l = j then 1 else 0, .const 0,
    fun l => ha.mul (e := 0) (.const _), fun v x => ?_⟩, .of_view (.const 0), fun _ => (add_zero _).symm⟩
  beta_reduce
  rw [L.pi_apply_eq_sum_univ x, mul_sum, zero_add]
  exact sum_congr rfl fun l _ => by rw [smul_eq_mul]; ring

theorem sum {ι : Type} (s : Finset ι) {g : ι → Point K → F2} (h : ∀ i, TwoTerms d (g i)) : TwoTerms d fun p => ∑ i ∈ s, g i p := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (of_view (.const 0)).congr le_rfl fun _ => sum_empty
  | insert i s hi ih => exact ((h i).add ih).congr le_rfl fun _ => sum_insert hi

end TwoTerms

/-- Wherever x lies outside U, the function g is a polynomial of degree at most e in the left view. -/
def LeftDegree (e : ℕ) (U : Submodule F2 (K → F2)) (g : Point K → F2) : Prop :=
  ∃ a : View K → F2, DegLE a e ∧ ∀ p, p.1.1 ∉ U → g p = a (view p)

theorem LeftDegree.mul {W : Submodule F2 (K → F2)} (h : LeftDegree e U g) (h' : LeftDegree e' U' g') (le : U ≤ W) (le' : U' ≤ W) :
    LeftDegree (e + e') W fun p => g p * g' p :=
  let ⟨_, ha, eq⟩ := h
  let ⟨_, ha', eq'⟩ := h'
  ⟨_, ha.mul ha', fun p hp => congrArg₂ (· * ·) (eq p fun h => hp (le h)) (eq' p fun h => hp (le' h))⟩

/-- g is affine in the left view, and in the right view as well unless x' is 0 or one other vector. -/
def SeenByBoth (g : Point K → F2) : Prop := LeftDegree 1 ⊥ g ∧ ∃ w, LeftDegree 1 (F2 ∙ w) fun p => g p.swap

/-- **Lemma 17.2.** A linear form in x is a sum of functions that both views see. -/
theorem linear_split [DecidableEq K] (L : (K → F2) →ₗ[F2] F2) :
    ∃ ν : Option (K → F2) → Point K → F2, (∀ i, SeenByBoth (ν i)) ∧ ∀ p, L p.1.1 = ∑ i, ν i p := by
  have deg {u : View K → K → F2} (hu : IsAffine u) : DegLE (fun v => L (u v)) 1 := (degLE_linearMap L).comp_affine hu
  have x : DegLE (fun v : View K => L v.1) 1 := deg (by fun_prop)
  have Y (w) : DegLE (fun v : View K => L (v.2.1 w)) 1 := deg (IsProj.isAffine (by fun_prop))
  have Y' (w) : DegLE (fun v : View K => L (v.2.2 w)) 1 := deg (IsProj.isAffine (by fun_prop))
  refine ⟨fun i p => i.elim (L p.1.1 + ∑ w, L (p.2.2 w)) fun w => L (p.2.2 w), ?_, fun p => ?_⟩
  · rintro (_ | w)
    · refine ⟨⟨_, x.add (.sum univ fun w _ => Y' w), fun _ _ => rfl⟩, 0, _, x.add (.sum univ fun w _ => Y w), fun p _ => ?_⟩
      simp only [view, Option.elim, map_add, sum_add_distrib, apply_ite L, map_zero, sum_ite_eq', mem_univ, ite_true]
      exact (by decide : ∀ a b s : F2, b + s = a + (s + (a + b))) _ _ _
    · refine ⟨⟨_, Y' w, fun _ _ => rfl⟩, w, _, Y w, fun p hp => ?_⟩
      have ne : w ≠ p.1.1 := fun e => hp (e ▸ Submodule.mem_span_singleton_self w)
      simp [view, ne]
  · simp only [Fintype.sum_option, Option.elim, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- The paper's 𝓘(U): φ vanishes on U and is constant on each of its cosets. -/
def Invariant (U : Submodule F2 (K → F2)) (φ : (K → F2) → F2) : Prop := φ 0 = 0 ∧ ∀ u ∈ U, φ.Periodic u

omit [Fintype K] in
theorem Invariant.vanishes {φ : (K → F2) → F2} (h : Invariant U φ) {u : K → F2} (hu : u ∈ U) : φ u = 0 := by
  rw [← h.1, ← h.2 u hu 0, zero_add]

omit [Fintype K] in
theorem Invariant.sup {φ : (K → F2) → F2} (h : Invariant U φ) {w : K → F2} (hw : φ.Periodic w) :
    Invariant (U ⊔ F2 ∙ w) φ := by
  refine ⟨h.1, fun v hv x => ?_⟩
  obtain ⟨u, hu, _, multiple, rfl⟩ := Submodule.mem_sup.1 hv
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 multiple
  rcases F2.eq_zero_or_one c with rfl | rfl
  · rw [zero_smul, add_zero, h.2 u hu]
  · rw [one_smul, ← add_assoc, hw, h.2 u hu]

/-- **Lemma 17.3.** At the cost of a linear form, a function becomes invariant under one more vector. -/
theorem one_more_vector {φ : (K → F2) → F2} (h : Invariant U φ) {w : K → F2} (hw : w ∉ U) :
    ∃ (L : (K → F2) →ₗ[F2] F2) (φ₁ φ₂ : (K → F2) → F2), Invariant (U ⊔ F2 ∙ w) φ₁ ∧
      Invariant (U ⊔ F2 ∙ w) φ₂ ∧ ∀ x, φ x = φ₁ x + L x * φ₂ x + φ w * L x := by
  obtain ⟨L, one, zero⟩ := Submodule.exists_le_ker_of_notMem hw
  replace one := F2.eq_one_of_ne_zero one
  have twice (x : K → F2) : x + w + w = x := funext fun l => CharTwo.add_cancel_right (x l) (w l)
  refine ⟨L, fun x => φ (x + L x • w), fun x => φ x + φ (x + w) + φ w, .sup ⟨by simpa using h.1, fun u hu x => ?_⟩ fun x => ?_,
    .sup ⟨?_, fun u hu x => ?_⟩ fun x => ?_, fun x => ?_⟩
  all_goals beta_reduce
  · rw [map_add, LinearMap.mem_ker.1 (zero hu), add_zero, add_right_comm, h.2 u hu]
  · rw [map_add, one, add_smul, one_smul, ← add_assoc, add_right_comm x, twice]
  · rw [h.1, zero_add, zero_add, CharTwo.add_self_eq_zero]
  · rw [add_right_comm x, h.2 u hu, h.2 u hu]
  · rw [twice, add_comm (φ x)]
  · rcases F2.eq_zero_or_one (L x) with e | e
    · simp [e]
    · rw [e, one_smul]
      exact (by decide : ∀ a b c : F2, a = b + 1 * (a + b + c) + c * 1) _ _ _

/-- **Lemma 17.4.** The two factors are simplified in turn, until one of them is invariant under all vectors. -/
theorem alternate (j : ℕ) : ∀ {e : ℕ} {U U' : Submodule F2 (K → F2)} {w : K → F2} {φ γ : (K → F2) → F2} {μ : Point K → F2},
    2 * Fintype.card K ≤ j + finrank F2 U + finrank F2 U' → Invariant U φ → Invariant U' γ →
    LeftDegree e (U ⊔ F2 ∙ w) μ → (LeftDegree e U' fun p => μ p.swap) →
    TwoTerms (e + j + Fintype.card K) fun p => μ p * φ p.1.1 * γ p.2.1 := by
  classical
  induction j using Nat.strong_induction_on with | _ j ih => ?_
  intro e U U' w₀ φ γ μ dim hφ hγ left right
  by_cases full : ∀ x, x ∈ U
  · exact (TwoTerms.of_view (.const 0)).congr le_rfl fun p => by rw [hφ.vanishes (full _), mul_zero, zero_mul]
  obtain ⟨w, hw, larger⟩ : ∃ w ∉ U, U ⊔ F2 ∙ w₀ ≤ U ⊔ F2 ∙ w := by
    by_cases h : w₀ ∈ U
    · exact (not_forall.1 full).imp fun w hw =>
        ⟨hw, le_sup_of_le_left (sup_le le_rfl ((U.span_singleton_le_iff_mem w₀).2 h))⟩
    · exact ⟨w₀, h, le_rfl⟩
  have grows := Submodule.finrank_lt_finrank_of_lt (Submodule.lt_sup_iff_notMem.2 hw)
  have bound (W : Submodule F2 (K → F2)) : finrank F2 W ≤ Fintype.card K := W.finrank_le.trans_eq (finrank_fintype_fun_eq_card F2)
  have pos : 0 < j := by have := bound (U ⊔ F2 ∙ w); have := bound U'; omega
  obtain ⟨L, φ₁, φ₂, h₁, h₂, eq⟩ := one_more_vector hφ hw
  -- The first two terms: the mirror image of the induction hypothesis.
  have next {ψ ν} (hψ : Invariant (U ⊔ F2 ∙ w) ψ) (hν : SeenByBoth ν) :
      TwoTerms (e + j + Fintype.card K) fun p => μ p * ψ p.1.1 * γ p.2.1 * ν p := by
    obtain ⟨νl, w', νr⟩ := hν
    refine (ih (j - 1) (by omega) (w := w') (by omega) hγ hψ (right.mul νr le_sup_left le_sup_right)
      (left.mul νl larger bot_le)).mirror.congr (by omega) fun p => ?_
    show _ = μ p * ν p * γ p.2.1 * ψ p.1.1
    ring
  obtain ⟨ν, seen, split⟩ := linear_split L
  have first := next (ν := fun _ => 1) h₁ ⟨⟨_, .const 1, fun _ _ => rfl⟩, 0, _, .const 1, fun _ _ => rfl⟩
  have second := TwoTerms.sum univ fun i => next h₂ (seen i)
  -- The last term is linear in x, and γ vanishes wherever the right view does not give μ.
  obtain ⟨a, ha, agrees⟩ := right
  have last := (TwoTerms.of_linear (ha.mul ((DegLE.of_card_le le_rfl fun x => γ x * φ w).comp_affine
    (f := fun v : View K => v.1) (by fun_prop))) L).mirror.congr (d' := e + j + Fintype.card K) (by omega) fun _ => rfl
  refine ((first.add second).add last).congr le_rfl fun p => ?_
  show _ = _ + a (view p.swap) * (γ p.2.1 * φ w) * L p.1.1
  rw [← mul_sum, ← split, eq]
  by_cases inside : p.2.1 ∈ U'
  · simp [hγ.vanishes inside]
  · rw [show μ p = _ from agrees p.swap inside]
    ring

/-- **Lemma 17.1.** -/
theorem twoTerms (π : (K → F2) → F2) : TwoTerms (3 * Fintype.card K) fun p : Point K => π (p.1.1 + p.2.1) := by
  classical
  have left (φ : (K → F2) → F2) : TwoTerms (3 * Fintype.card K) fun p : Point K => φ p.1.1 :=
    .of_view ((DegLE.of_card_le (by omega) φ).comp_affine (f := fun v : View K => v.1) (by fun_prop))
  have centered (φ : (K → F2) → F2) : Invariant ⊥ fun x => φ x - φ 0 :=
    ⟨sub_self _, fun u hu x => by rw [(Submodule.mem_bot F2).1 hu, add_zero]⟩
  have product (φ γ : (K → F2) → F2) : TwoTerms (3 * Fintype.card K) fun p : Point K => φ p.1.1 * γ p.2.1 :=
    ((((alternate (2 * Fintype.card K) (e := 0) (w := 0) (μ := fun _ => 1) (by omega) (centered φ) (centered γ)
      ⟨_, .const 1, fun _ _ => rfl⟩ ⟨_, .const 1, fun _ _ => rfl⟩).congr (by omega) fun _ => rfl).add
      (left fun x => (φ x - φ 0) * γ 0)).add (left fun x => φ 0 * γ x).mirror).congr le_rfl fun p => by
        simp only [Prod.fst_swap]
        ring
  exact (TwoTerms.sum univ fun w => product (fun x => if x = w then 1 else 0) fun x => π (w + x)).congr le_rfl fun p => by simp

end NearLinearGoldreich.Views
