import StaggeredPairwiseClasses
import StaggeredOptionInstances

/-! staggered_bound with the options plugged in.  ob = full_counted in place of full_one. -/
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts
variable {F ι R J K : Type} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [Fintype R] [Fintype J]
  [DecidableEq J] [Field K] [Algebra F K] [Fintype K] {κ a t0 D D' ρ1 om : ℕ} (σ0 t' : ℕ) (ob : Bool)
  (hK : finrank F K = D) (hD : 2 ≤ D) (hD' : 2 ≤ D') (ha : κ + t0 ≤ a) (hb : ob → ρ1 ≤ a - κ - t')
  {mu ε β : ℚ} (hmu : 0 < mu) (hε : 0 < ε) (hβ : 0 < β)
  {mm : ℕ → ℕ → ℕ} (hm : ∀ σ u, σ + u < t0 → σ < mm σ u ∧ mm σ u ≤ 2 * σ + 1 ∧ κ + mm σ u + u ≤ a)
  {w : ℕ → ℕ → ℚ} (hw : ∀ σ u, wt (Fintype.card ι) (Fintype.card F) t0 σ u ≤ w σ u)
  {low : ℕ → ℕ → Bool} {xx : ℕ → ℕ → ℕ → ℕ} (hom : ∀ σ u σ' u', low σ u → low σ' u' → κ + σ + σ' < om)
  (hx : ∀ ω σ u, 0 < xx ω σ u → xx ω σ u + 2 * ω + u ≤ a) (x : ι → F) (v : ι → R → F)
def eB (ob : Bool) (q n κ a t0 t' : ℕ) (E β : ℚ) : ℚ :=
  if ob then E * sumFull q n κ a t0 t' (cntB q (a - κ)) ^ 2 / β ^ 2 else 0
def bB (ob : Bool) (q n κ a t0 t' : ℕ) (β : ℚ) : ℚ := if ob then β else sumFull q n κ a t0 t' fun _ => 1
include hK hD hD' ha hb hmu hε hβ hm hw hom hx

/-- the terminal form: one sample of degree D, φ uniform, high_one_sample -/
theorem staggered_one [DecidableEq R] (A : Finset K) (hG : ∀ ξ ∈ A, D ≤ (minpoly F ξ).natDegree) (hN0 : 0 < A.card)
    (hN : 2 * t0 ≤ A.card) {wX : ℚ} (hX : 0 ≤ wX)
    (hh : ∀ σ u, σ + u < t0 → ¬ low σ u → κ + 2 * σ + 1 - D ≤ a - u ∧
      wt (Fintype.card ι) (Fintype.card F) t0 σ u ≤ wX)
    (h3 : sumHi (Fintype.card F) (Fintype.card ι) t0 low (cntHigh (Fintype.card ι) κ a D) ≤ β / 2) :
    let q := Fintype.card F; let n := Fintype.card ι; let c0 : ℚ := 1 / Fintype.card K
    PinST (fun (ω : Unit → A × (R → K)) j => (ω j).1.1) (fun ω j => (ω j).2) x v κ a D' σ0 t'
      (epsS q n κ a t0 ρ1 om (fun _ : Unit => A.card) c0 1 mu ε β
        (2 * (c0 * ((2 * κ + 3 * t0 : ℕ) / A.card + c0)) *
          sumHi q n t0 low (fun σ u => LaFitted q n κ a σ u (mm σ u)) ^ 3 / β ^ 3)
        (eB ob q n κ a t0 t' (Ecal (fun _ : Unit => A.card) (κ + 2 * t0 - 2) (c0 + 0)) β) mm low xx w)
      (epsG1 q n κ a t0 ρ1 1 D mu ε β β (bB ob q n κ a t0 t' β) wX) (epsG2 q n t0 D' σ0 mu wX) := by
  have : Module.Finite F K := Module.Finite.of_finite
  have c1 : (0 : ℚ) ≤ 1 / Fintype.card K := by positivity
  have hA : Pairwise fun _ _ : Unit => Disjoint A A := Subsingleton.pairwise
  have hS : ∀ ξ : Unit → K, (∀ j, ξ j ∈ A) → Sep F ξ D := fun ξ h =>
    sep_of (fun j => hG _ (h j)) (Function.injective_of_subsingleton _)
  have G := gen_wise (twoWise_unif (R := R)) c1 (by simp) (fun _ : Unit => A) hA (fun _ => hN0) hS (κ + 2 * t0 - 2)
  refine staggered_bound twoWise_unif c1 le_rfl (by simp) σ0 t' hK hD hD' (by simp) (by simpa using Fintype.one_lt_card)
    (fun _ : Unit => A) hA (fun _ => hG) hS (fun _ => hN0) (fun _ => by simpa using (by exact_mod_cast hN :
      (2 * t0 : ℚ) ≤ A.card)) ha hmu hε hβ hX hm hw hom hx x v
    (high_one_sample twoWise_unif c1 hD (fun _ : Unit => A) (fun _ => hG) hβ (by omega) (classBound_mm x v mm hm) hh h3) ?_
  cases ob
  exacts [full_one, full_counted G (by omega) le_rfl hβ ha (hb rfl)]
end SampledLists
#print axioms SampledLists.staggered_one
