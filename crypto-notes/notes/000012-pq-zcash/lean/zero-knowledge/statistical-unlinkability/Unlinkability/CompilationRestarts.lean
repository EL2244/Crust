import Unlinkability.CompilationCore
/-! Compilation theorem: independent attempts (restarts) as one Prover with R·N leaves. -/
set_option linter.unusedSectionVars false
namespace HashProofs.CompileCore
open Finset

theorem avg_pi {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A] (i : ι)
    (g : A → ℝ) :
    (∑ x : ι → A, g (x i)) / Fintype.card (ι → A) = (∑ a, g a) / Fintype.card A := by
  have e := Equiv.funSplitAt i A
  rw [← Equiv.sum_comp (Equiv.funSplitAt i A).symm, Fintype.card_congr e, Fintype.card_prod,
    Fintype.sum_prod_type]
  have c1 := cardV_pos (V := A)
  have c2 := cardV_pos (V := {j // j ≠ i} → A)
  simp only [Equiv.funSplitAt_symm_apply, dite_true, sum_const, card_univ, nsmul_eq_mul,
    ← mul_sum, Nat.cast_mul]
  field_simp

theorem sum_push' {Ω A : Type*} [Fintype Ω] [DecidableEq A] (f : Ω → A) (φ : A → ℝ) (s : Finset A)
    (hs : ∀ r, f r ∈ s) :
    ∑ r, φ (f r) = ∑ v ∈ s, (∑ r, if f r = v then (1 : ℝ) else 0) * φ v := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [ite_mul, hs r]

/-- equal laws tensorise -/
theorem law_pi {ι Ω Ω' W : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω] [Fintype Ω']
    (a : ι → Ω → W) (a' : ι → Ω' → W)
    (H : ∀ i (g : W → ℝ), (∑ r, g (a i r)) / Fintype.card Ω = (∑ r, g (a' i r)) / Fintype.card Ω')
    (g : (ι → W) → ℝ) :
    (∑ r : ι → Ω, g (fun i => a i (r i))) / Fintype.card (ι → Ω)
      = (∑ r : ι → Ω', g (fun i => a' i (r i))) / Fintype.card (ι → Ω') := by
  classical
  let s := univ.image (fun (r : ι → Ω) i => a i (r i)) ∪ univ.image (fun (r : ι → Ω') i => a' i (r i))
  have key : ∀ {Ω : Type _} [Fintype Ω] (a : ι → Ω → W) (v : ι → W),
      (∑ r : ι → Ω, if (fun i => a i (r i)) = v then (1 : ℝ) else 0) / Fintype.card (ι → Ω)
        = ∏ i, ((∑ r, if a i r = v i then (1 : ℝ) else 0) / Fintype.card Ω) := by
    intro Ω _ a v
    rw [prod_div_distrib, Fintype.prod_sum]
    congr 1
    · refine sum_congr rfl fun r _ => ?_
      rw [Fintype.prod_ite_zero]; simp [funext_iff]
    · simp
  have key' : ∀ {Ω : Type _} [Fintype Ω] (a : ι → Ω → W) (v : ι → W),
      (∑ r : ι → Ω, if (fun i => a i (r i)) = v then (1 : ℝ) else 0) / Fintype.card (ι → Ω)
        = ∏ i, ((∑ r, if a i r = v i then (1 : ℝ) else 0) / Fintype.card Ω) := by
    intro Ω _ a v
    rw [prod_div_distrib, Fintype.prod_sum]
    congr 1
    · refine sum_congr rfl fun r _ => ?_
      rw [Fintype.prod_ite_zero]; simp [funext_iff]
    · simp
  rw [sum_push' (fun (r : ι → Ω) i => a i (r i)) g s (by intro r; simp [s]),
    sum_push' (fun (r : ι → Ω') i => a' i (r i)) g s (by intro r; simp [s]), sum_div, sum_div]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_div_right_comm, mul_div_right_comm, key a v, key' a' v]
  congr 1
  exact prod_congr rfl fun i _ => H i (fun w => if w = v i then 1 else 0)

variable {ι J M V K K0 Z W Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype K0] [Fintype J]
  [DecidableEq J] [AddCommGroup M] [Fintype M]
  [Fintype V] [Fintype K] [Fintype Z] [DecidableEq Z] [DecidableEq V] [Nonempty V] [Nonempty K]
  [Fintype Ω] [Nonempty Ω]
  {T : K0 → V → M} {key : J → K → K0} {h : ι → J → M × V → Z} {opened : W → J → Bool}
  {ans : W → J → M}

/-- all attempts i : ι side by side, with independent keys, coins, salts; everything public of every
attempt is in the view, so "first Good attempt within the caps, else bot" is a function of it -/
def Prover.pi (P : ∀ i, Prover T key (h i) opened ans Ω) :
    Prover T (fun (j : ι × J) (k : ι → K) => key j.2 (k j.1)) (fun j => h j.1 j.2)
      (fun (v : ι → W) j => opened (v j.1) j.2) (fun v j => ans (v j.1) j.2) (ι → Ω) where
  f k r d j := (P j.1).f (k j.1) (r j.1) (fun b => d (j.1, b)) j.2
  D k r s j := (P j.1).D (k j.1) (r j.1) (fun b => s (j.1, b)) j.2
  view k r d i := (P i).view (k i) (r i) (fun b => d (i, b))
  hD k r s d := by
    constructor
    · rintro rfl j
      exact ((P j.1).hD (k j.1) (r j.1) (fun b => s (j.1, b)) _).mp rfl j.2
    · intro H
      funext j
      exact congrFun (((P j.1).hD (k j.1) (r j.1) (fun b => s (j.1, b)) (fun b => d (j.1, b))).mpr
        (fun b => H (j.1, b))) j.2
  hU := by
    rintro ⟨i, j⟩ g
    rw [← (P i).hU j g]
    set G : K → Ω → (J → V) → ℝ :=
      fun k r s => g (key j k) ((P i).f k r ((P i).D k r s) j) (s j) with hG
    have e1 : ∀ k r, (∑ s : ι × J → V, G k r (fun b => s (i, b))) / Fintype.card (ι × J → V)
        = (∑ s, G k r s) / Fintype.card (J → V) := by
      intro k r
      rw [← avg_pi i (G k r), Fintype.card_congr (Equiv.curry ι J V),
        ← Equiv.sum_comp (Equiv.curry ι J V)]
      rfl
    have e2 := fun k => avg_pi i (fun r => (∑ s, G k r s) / Fintype.card (J → V))
    have e3 := avg_pi i (fun k => (∑ r, (∑ s, G k r s) / Fintype.card (J → V)) / Fintype.card Ω)
    have e4 := e3
    conv at e4 => lhs; simp only [← e2]
    conv at e4 => lhs; simp only [← e1]
    simp only [← sum_div] at e4
    show (∑ k : ι → K, ∑ r : ι → Ω, ∑ s : ι × J → V, G (k i) (r i) (fun b => s (i, b))) / _ = (∑ k, ∑ r, ∑ s, G k r s) / _
    calc _ = _ := by rw [mul_comm, mul_comm (Fintype.card (ι → K) : ℝ), ← div_div, ← div_div]
      _ = _ := e4
      _ = _ := by ring
  hans k r d j hj := (P j.1).hans _ _ _ _ hj

theorem Prover.pi_law {Ω' : Type*} [Fintype Ω'] [Nonempty Ω']
    (P : ∀ i, Prover T key (h i) opened ans Ω) (P' : ∀ i, Prover T key (h i) opened ans Ω')
    (hW : ∀ i k d (g : W → ℝ), (∑ r, g ((P i).view k r d)) / Fintype.card Ω
      = (∑ r, g ((P' i).view k r d)) / Fintype.card Ω') (k d) (g : (ι → W) → ℝ) :
    (∑ r, g ((Prover.pi P).view k r d)) / Fintype.card (ι → Ω)
      = (∑ r, g ((Prover.pi P').view k r d)) / Fintype.card (ι → Ω') :=
  law_pi (fun i r => (P i).view (k i) r (fun b => d (i, b)))
    (fun i r => (P' i).view (k i) r (fun b => d (i, b))) (fun i g => hW i _ _ g) g
end HashProofs.CompileCore
#print axioms HashProofs.CompileCore.Prover.pi
#print axioms HashProofs.CompileCore.Prover.pi_law
