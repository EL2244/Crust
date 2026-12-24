import StaggeredMainStep
import PairwiseSeedsHilbert
import AlgebraicRounds

/-! staggered_bound for classes and two-wise seeds; uniform φ is two-wise. -/
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts
open UniformProbability (Pr Pr_mono)
variable {F ι R J K : Type} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [Fintype R] [Fintype J]
  [DecidableEq J] [Field K] [Algebra F K] [Fintype K]

theorem twoWise_unif [DecidableEq R] : TwoWise (fun (o : R → K) => o) (1 / Fintype.card K) := by
  refine ⟨fun a h => Pr_aff (.inl h), fun a b h => ?_⟩
  have := Pr_kill (F := K) (G := K) (Submodule.span K (Set.range ![a, b])) (finrank_span_eq_card h).ge
  rw [← Pr_equiv (dotProductEquiv K R).toEquiv] at this
  refine (Pr_mono fun o k => ?_).trans (this.trans (by simp))
  refine fun u hu => Submodule.span_le (p := LinearMap.ker (dotProductEquiv K R o)).2 ?_ hu
  rintro _ ⟨i, rfl⟩
  fin_cases i
  exacts [k.1, k.2]

/-- the bound on a pair of items -/
def sBI (q p : ℕ) (c0 E : ℚ) (ρ ρ' : ℕ) : ℚ := (ρ + 2) / (1 - p / q : ℚ) ^ 3 * q ^ (2 * ρ + ρ') * (c0 ^ p * E)
/-- ε1 of staggered_bound; εH, εB are the terms of the two options -/
def epsS (q n κ a t0 ρ1 om : ℕ) (N : J → ℕ) (c0 wq mu ε β εH εB : ℚ) (mm : ℕ → ℕ → ℕ) (low : ℕ → ℕ → Bool)
    (xx : ℕ → ℕ → ℕ → ℕ) (w : ℕ → ℕ → ℚ) : ℚ :=
  splS q n κ a (min ρ1 t0) (q ^ 2) (fun δ o => Ecal N δ (c0 + o)) / β +
    (sumI q n κ a t0 ρ1 (sBI q (Fintype.card J) c0 (Ecal N (κ + 2 * t0) c0)) / β ^ 2 + (εH + (εB +
      sumP n κ a t0 om low xx (fun σ u => LaFitted q n κ a σ u (mm σ u)) (fun k σ u => Lax q n κ a k σ u (mm σ u))
        w (pK q N c0 wq) mu / ε)))

theorem staggered_bound {C : Type} [Fintype C] {φ : C → R → K} {c0 wq : ℚ} (W : TwoWise φ c0) (c1 : 0 ≤ c0) (w1 : 1 ≤ wq)
    (w2 : c0 * Fintype.card K ≤ wq) {κ a t0 D D' ρ1 om : ℕ} (σ0 t' : ℕ) (hK : finrank F K = D) (hD : 2 ≤ D)
    (hD' : 2 ≤ D') (hp : 0 < Fintype.card J) (hq : Fintype.card J < Fintype.card F) (A : J → Finset K)
    (hA : Pairwise fun j j' => Disjoint (A j) (A j')) (hG : ∀ j, ∀ ξ ∈ A j, D ≤ (minpoly F ξ).natDegree)
    (hS : ∀ ξ : J → K, (∀ j, ξ j ∈ A j) → Sep F ξ D) (hN0 : ∀ j, 0 < (A j).card)
    (hN : ∀ j, 2 * Fintype.card J * t0 * wq ≤ (A j).card) (ha : κ + t0 ≤ a)
    {mu ε β εH βH wX εB βB : ℚ} (hmu : 0 < mu) (hε : 0 < ε) (hβ : 0 < β) (hX : 0 ≤ wX)
    {mm : ℕ → ℕ → ℕ} (hm : ∀ σ u, σ + u < t0 → σ < mm σ u ∧ mm σ u ≤ 2 * σ + 1 ∧ κ + mm σ u + u ≤ a)
    {w : ℕ → ℕ → ℚ} (hw : ∀ σ u, wt (Fintype.card ι) (Fintype.card F) t0 σ u ≤ w σ u)
    {low : ℕ → ℕ → Bool} {xx : ℕ → ℕ → ℕ → ℕ} (hom : ∀ σ u σ' u', low σ u → low σ' u' → κ + σ + σ' < om)
    (hx : ∀ ω σ u, 0 < xx ω σ u → xx ω σ u + 2 * ω + u ≤ a) (x : ι → F) (v : ι → R → F)
    (hH : HighSpec x v κ a t0 (fun (ω : ∀ j, A j × C) j => (ω j).1.1) (fun ω j => φ (ω j).2) low εH βH wX)
    (hF : FullSpec x v κ a t0 (fun (ω : ∀ j, A j × C) j => (ω j).1.1) (fun ω j => φ (ω j).2) ρ1 t' εB βB) :
    PinST (fun (ω : ∀ j, A j × C) j => (ω j).1.1) (fun ω j => φ (ω j).2) x v κ a D' σ0 t'
      (epsS (Fintype.card F) (Fintype.card ι) κ a t0 ρ1 om (fun j => (A j).card) c0 wq mu ε β εH εB mm low xx w)
      (epsG1 (Fintype.card F) (Fintype.card ι) κ a t0 ρ1 (Fintype.card J) D mu ε β βH βB wX)
      (epsG2 (Fintype.card F) (Fintype.card ι) t0 D' σ0 mu wX) := by
  have q1 : (1 : ℚ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have f0 : (0 : ℚ) < 1 - Fintype.card J / Fintype.card F := by
    rw [sub_pos, div_lt_one (by positivity)]; exact_mod_cast hq
  have w0 := zero_le_one.trans w1
  have := staggered_bound_base _ _ σ0 t' (gen_wise W c1 hp A hA hN0 hS t0) le_rfl hK hD hD' ha hmu hε hβ hX hw
    (p := pK (Fintype.card F) (fun j => (A j).card) c0 wq) (fun ω => by unfold pK Ecal; split_ifs <;> positivity)
    (fun k σ u => mul_nonneg (by positivity) (div_nonneg (sub_nonneg.2 (one_le_pow₀ q1.le)) (sub_pos.2 q1).le))
    (classBound_mm x v mm hm) (classX_mm mm hm) hom hx
    (fun ω P π a b c => by
      have c := (mem_Cand x v κ _ t0).1 c
      have := (nrm_le'.1 (le_refl (nrm κ π))).1
      exact twowise_seed_bound W c1 w1 w2 hp A hA (hK ▸ hG) hN a b c.1.1.ne_zero (by omega))
    (sB := sBI (Fintype.card F) (Fintype.card J) c0 (Ecal (fun j => (A j).card) (κ + 2 * t0) c0))
    (fun ρ ρ' => by unfold sBI Ecal; positivity)
    (fun ρ ρ' T T' r r' a a' b b' => (two_planes_bound W c1 hK hD a b a' b' hp A hA hN0 hG f0 le_rfl ρ ρ').trans
      ((mul_le_mul_of_nonneg_left (Ecal_mono _ (show _ ≤ κ + 2 * t0 by omega) c1 le_rfl) (by positivity)).trans
        (le_of_eq (by
          rw [show max ρ (3 * ρ + 2 - (ρ + 1 + 1)) = 2 * ρ by omega,
            show ρ' - (ρ' + 1 - min (ρ' + 1) ((ρ' + 1 + 1 + ρ') / 2)) = ρ' by omega, sBI]
          push_cast; ring)))) hH hF
  rwa [zero_add] at this
end SampledLists
#print axioms SampledLists.staggered_bound
#print axioms SampledLists.twoWise_unif
