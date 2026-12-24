import CommitFirst.SingleLevelLemmas

/-! The merged-residue theorem, from PinP. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Polynomial Finset Module
namespace CommitFirst
open SampledLists PinProtocolCounts PinRoundKnowledge Pt Fold
open UniformProbability (Pr Pr_mono Pr_false Pr_nonneg)
variable {F0 F K U R J : Type} [Field F0] [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F0 K] [Algebra F K]
  [Fintype U] [DecidableEq U] [Fintype R] [Fintype J] {b n l : ℕ}
  {U2 Re Rl JE JL Ω ΩE ΩL ι ι2 C C2 X S0 : Type} [Fintype U2] [DecidableEq U2] [Fintype Re] [Fintype Rl]
  [DecidableEq Re] [DecidableEq Rl] [DecidableEq J] [Fintype JE] [DecidableEq JE] [Fintype JL] [DecidableEq JL]
  [Fintype Ω] [Fintype ΩE] [Fintype ΩL] [Fintype ι] [DecidableEq ι] [Fintype ι2] [DecidableEq ι2] [Fintype C]
  [Fintype C2] {b2 n2 l2 lh : ℕ}

/-- a fraction on (x, M v) proportional to a tuple with denominator prime to M is (p, M g) -/
lemma split {M : F[X]} {π' τ : PG F R} {κ σ : ℕ} (M0 : M ≠ 0) (hc : IsCoprime M τ.1) (r : Red π')
    (hn : nrm (κ + M.natDegree) π' ≤ σ) (e : cross (π'.1 * M, π'.2) τ = 0) :
    ∃ π : PG F R, π' = (π.1, fun i => M * π.2 i) ∧ Red π ∧ nrm κ π ≤ σ ∧ cross π τ = 0 ∧
      ∀ (ξ y : K) φ, Fit ξ φ (y * aeval ξ M) π' → Fit ξ φ y τ → Fit ξ φ y π := by
  have e' : ∀ i, π'.2 i * τ.1 = τ.2 i * (π'.1 * M) := fun i => sub_eq_zero.1 (congrFun e i)
  choose g hg using fun i => hc.dvd_of_dvd_mul_right (z := τ.1) (y := π'.2 i) ⟨τ.2 i * π'.1, by rw [e']; ring⟩
  obtain ⟨n1, n2⟩ := nrm_le.1 hn
  have c : ∀ i, g i * τ.1 = τ.2 i * π'.1 := fun i => mul_left_cancel₀ M0 (by
    rw [← mul_assoc, ← hg, e']; ring)
  refine ⟨(π'.1, g), Prod.ext rfl (funext hg), ⟨r.1, ?_⟩, nrm_le.2 ⟨n1, fun i => ?_⟩,
    funext fun i => sub_eq_zero.2 (c i), fun ξ y φ f f' => ?_⟩
  · obtain ⟨a, d, h⟩ := r.2
    exact ⟨a, fun i => d i * M, by simpa only [hg, mul_assoc] using h⟩
  · by_cases z : g i = 0
    · simp [z]
    · have := n2 i
      rw [hg, natDegree_mul M0 z] at this
      show (g i).natDegree ≤ _
      omega
  · obtain ⟨a, d, h⟩ := hc
    have h := congrArg (aeval ξ) h
    have k : (∑ i, φ i * aeval ξ (g i)) * aeval ξ τ.1 = (∑ i, φ i * aeval ξ (τ.2 i)) * aeval ξ π'.1 := by
      simp only [sum_mul, mul_assoc, ← map_mul, c]
    simp only [Fit, hg, map_mul, map_add, map_one, mul_left_comm _ (aeval ξ M), ← mul_sum] at f f' h ⊢
    rw [f'] at k
    linear_combination aeval ξ a * f + aeval ξ d * k - (∑ i, φ i * aeval ξ (g i) - y * aeval ξ π'.1) * h

lemma cross_uniq {π π' τ : PG F R} (r : Red π) (r' : Red π') (h : τ.1 ≠ 0) (c : cross π τ = 0)
    (c' : cross π' τ = 0) : π = π' :=
  PinRoundKnowledge.red_eq r r' (funext fun i => mul_right_cancel₀ h (by
    have a := congrFun c i; have a' := congrFun c' i
    simp only [cross, Pi.zero_apply] at a a' ⊢
    linear_combination π'.1 * a - π.1 * a'))

namespace T3
variable (P : T3 F0 F K U U2 R Re Rl J JE JL Ω ΩE ΩL ι ι2 C C2 X S0 b n l b2 n2 l2 lh)
/-- premises on level 1 -/
structure OK1 (σ t : ℕ) (εp εg La kl : ℚ) : Prop where
  h2 : 2 ≤ finrank F K
  hZ : ∀ ζ, P.Zs ζ → Gen F ζ (finrank F K)
  hξ : ∀ ω, P.P1.ok ω → ∀ j, Gen F (P.P1.ξ ω j) (finrank F K)
  hσ : σ < finrank F K
  hu : P.u0 ≠ 0
  pin : ∀ v, PinP (Fin 1 → F) P.P1.ok P.P1.ξ P.P1.φ P.p1.x v P.κp P.a (finrank F K) σ t εp εg
  cnt : ∀ v : ι → R → F, Cnt P.p1.x v P.κp P.a σ t La
  kill : Kill F P.P1.ξ P.P1.φ (P.κp + finrank F K * b + 2 * σ) kl
  ha : P.κp + σ + t < P.a
  hg : 0 ≤ εg

/-- a agreements of G give π back, and the top claim is the claim on y' -/
def Back1 (t : C1 F K R J Ω ι b n) (y : J → K) (π : PG F R) : Prop :=
  ∀ (G : F[X]) (E : Finset ι), G.degree < P.κp → Tr P.p1.x E → E.card = P.a → (∀ i ∈ E, P.ok1 t y G i) →
    Red (π.1, fun r => P.L1.Mp t.ζ * π.2 r) ∧ Ker P.p1.x (fun i r => P.Mx t i * t.tb.1 i r) P.κp
      (P.L1.Wv P.p1.x (fun i r => P.Mx t i * t.tb.1 i r) (P.P1.ξ t.ω) (P.P1.φ t.ω)
        (fun j => y j * aeval (P.P1.ξ t.ω j) (P.L1.Mp t.ζ)) t.ζ (P.L1.psi t.Bw t.ζ) 0) E
      (π.1, fun r => P.L1.Mp t.ζ * π.2 r) ∧ (IsUnit (P.L1.el t.ζ t.c.2) → P.tG t G = P.tc t →
        ∃ y', P.L1.top t.ζ y' = aeval t.ζ t.h ∧ Fit (th P.L1.T t.ζ) (P.L1.psi t.Bw t.ζ) y' π)

variable {P}
/-- **The merged-residue theorem.** -/
theorem fit_anchored {σ t : ℕ} {εp εg La kl : ℚ} (O : P.OK1 σ t εp εg La kl) (tb : Tb F ι R) :
    ∃ bad, Pr bad ≤ Fintype.card K * εp + (Fintype.card K * La) ^ 2 / 2 * kl ∧ ∀ ω, P.P1.ok ω → ¬ bad ω →
      ∀ y, ∃ π : PG F R, π.1 ≠ 0 ∧ nrm P.κ π ≤ σ ∧ ∀ Bw h,
        Pr (fun c : K × (J → K) × (Fin b → K) => P.Zs c.1 ∧ ¬ P.Back1 ⟨tb, ω, Bw, h, c.1, c.2⟩ y π) ≤
          finrank F K / Fintype.card K + εg := by
  classical
  let vz : K → ι → R → F := fun ζ i r => (P.L1.Mp ζ).eval (P.p1.x i) * tb.1 i r
  choose bad b1 b2 using fun ζ => O.pin (vz ζ)
  choose Cz c1 c2 using fun ζ => O.cnt (vz ζ)
  have md := fun ζ h => P.L1.Mp_deg (O.hZ ζ h)
  obtain ⟨bu, u1, u2⟩ := uniq (L := Fintype.card K * La) O.kill ((univ.filter P.Zs).sigma Cz) (by
      rw [card_sigma]; push_cast
      refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity).trans
        ((sum_le_sum fun ζ _ => c1 ζ).trans (by simp)))
    (fun a => (a.2.1 * P.L1.Mp a.1, a.2.2)) fun a h a' h' i => by
      simp only [mem_sigma, mem_filter, c2, nrm_le] at h h'
      have := md _ h.1.2; have := md _ h'.1.2; have := h.2.2.1.2 i; have := h'.2.2.1.2 i
      have := natDegree_mul_le (p := a.2.1) (q := P.L1.Mp a.1)
      have := natDegree_mul_le (p := a'.2.1) (q := P.L1.Mp a'.1)
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_) <;> exact natDegree_mul_le.trans (by dsimp only; omega)
  refine ⟨_, Pr_or ((union univ bad _ (fun ζ _ => b1 ζ) (fun ω => ∃ ζ, bad ζ ω)
    fun ω ⟨ζ, h⟩ => ⟨ζ, mem_univ _, h⟩).trans (by simp)) u1, fun ω ok nb y => ?_⟩
  have ft : ∀ ζ (π' : PG F R) j, Fit (P.P1.ξ ω j) (P.P1.φ ω j) (y j * aeval (P.P1.ξ ω j) (P.L1.Mp ζ)) π' →
      Fit (P.P1.ξ ω j) (P.P1.φ ω j) (y j) (π'.1 * P.L1.Mp ζ, π'.2) := fun ζ π' j f => by
    simp only [Fit, map_mul] at f ⊢; rw [f]; ring
  obtain ⟨ζ1, π, p0, pn, H⟩ : ∃ (ζ1 : K) (π : PG F R), π.1 ≠ 0 ∧ nrm P.κ π ≤ σ ∧ ∀ ζ, P.Zs ζ →
      aeval ζ (minpoly F ζ1) ≠ 0 → ∀ π' ∈ Cz ζ,
      (∀ j, Fit (P.P1.ξ ω j) (P.P1.φ ω j) (y j * aeval (P.P1.ξ ω j) (P.L1.Mp ζ)) π') →
      π' = (π.1, fun r => P.L1.Mp ζ * π.2 r) ∧ ∀ j, Fit (P.P1.ξ ω j) (P.P1.φ ω j) (y j) π := by
    have d0 : nrm P.κ ((1, 0) : PG F R) ≤ σ := nrm_le.2 (by simp)
    by_cases e : ∃ ζ1, P.Zs ζ1 ∧ ∃ π1 ∈ Cz ζ1,
      ∀ j, Fit (P.P1.ξ ω j) (P.P1.φ ω j) (y j * aeval (P.P1.ξ ω j) (P.L1.Mp ζ1)) π1
    swap
    · exact ⟨0, (1, 0), one_ne_zero, d0, fun ζ z _ π' a f => absurd ⟨ζ, z, π', a, f⟩ e⟩
    obtain ⟨ζ1, z1, π1, m1, f1⟩ := e
    have r1 := (c2 _ _).1 m1
    have sp := fun ζ z (n : aeval ζ (minpoly F ζ1) ≠ 0) π' (a : π' ∈ Cz ζ) (f : ∀ j, Fit (P.P1.ξ ω j) (P.P1.φ ω j)
      (y j * aeval (P.P1.ξ ω j) (P.L1.Mp ζ)) π') => split (K := K) (κ := P.κ) (σ := σ)
      (τ := (π1.1 * P.L1.Mp ζ1, π1.2)) (md ζ z).2 ((P.L1.cop' (O.hZ ζ z) r1.1.1.ne_zero
        ((nrm_le.1 r1.2.1).1.trans_lt O.hσ)).mul_right (P.L1.cop n)) ((c2 _ _).1 a).1
      (by rw [(md ζ z).1]; exact ((c2 _ _).1 a).2.1)
      (u2 ω (fun k => nb (.inr k)) y ⟨ζ, π'⟩ (by simp [z, a]) ⟨ζ1, π1⟩ (by simp [z1, m1])
        (fun j => ft _ _ j (f j)) fun j => ft _ _ j (f1 j))
    by_cases e : ∃ π : PG F R, Red π ∧ nrm P.κ π ≤ σ ∧ cross π (π1.1 * P.L1.Mp ζ1, π1.2) = 0
    · obtain ⟨π, r, pn, c⟩ := e
      refine ⟨ζ1, π, r.1.ne_zero, pn, fun ζ z n π' a f => ?_⟩
      obtain ⟨π2, a1, a2, -, a4, a5⟩ := sp ζ z n π' a f
      obtain rfl := cross_uniq r a2 (mul_ne_zero r1.1.1.ne_zero (md _ z1).2) c a4
      exact ⟨a1, fun j => a5 _ _ _ (f j) (ft _ _ j (f1 j))⟩
    · refine ⟨ζ1, (1, 0), one_ne_zero, d0, fun ζ z n π' a f => ?_⟩
      obtain ⟨π2, -, a2, a3, a4, -⟩ := sp ζ z n π' a f
      exact absurd ⟨π2, a2, a3, a4⟩ e
  refine ⟨π, p0, pn, fun Bw h => (Pr_step (fun ζ => ((minpoly F ζ1).map (algebraMap F K)).eval ζ = 0) _ O.hg
    fun ζ n => ?_).trans (add_le_add (Pr_poly (Polynomial.map_ne_zero (minpoly.ne_zero (.of_finite F ζ1)))
      (natDegree_map_le.trans (minpoly.natDegree_le ζ1))) le_rfl)⟩
  rw [eval_map_algebraMap] at n
  by_cases z : P.Zs ζ
  swap
  · rw [Pr_false fun _ k => z k.1]; exact O.hg
  obtain ⟨π', r, hn, N⟩ := b2 ζ ω ok (fun k => nb (.inl ⟨ζ, k⟩)) fun j => y j * aeval (P.P1.ξ ω j) (P.L1.Mp ζ)
  have g2 : ∀ j, Gen F (P.P1.ξ ω j) 2 := fun j p a d => O.hξ ω ok j p a (d.trans_le O.h2)
  refine le_trans (Pr_mono ?_) ((Pr_equiv (Equiv.funUnique (Fin 1) _).symm _).le.trans (P.L1.coin (φ := P.P1.φ ω)
    (y := fun j => y j * aeval (P.P1.ξ ω j) (P.L1.Mp ζ)) N id
    (fun _ => ⟨rfl, rfl, rfl⟩) (O.hξ ω ok) (O.hZ ζ z) O.h2 O.hu (P.L1.psi Bw ζ) 0))
  rintro c ⟨-, k⟩
  by_contra nk
  refine k fun G E g1 e1 e2 e3 => ?_
  obtain ⟨g, s1, s2⟩ := P.L1.shift (y := y) (φ := P.P1.φ ω) (u := P.u0) g2 (P.L1.Mp ζ) (P.L1.psi Bw ζ) c
  obtain ⟨o1, -, o3, o4⟩ := not_not.1 fun o => nk ⟨fun _ => G + g, E, fun _ => (degree_add_le _ _).trans_lt
    (max_lt g1 (s1.trans_le (by rw [(md ζ z).1]; exact_mod_cast Nat.le_add_left _ _))), e1, e2,
    fun s hs _ => by rw [eval_add, (e3 s hs).2]; exact (s2 _ _).symm, o⟩
  obtain ⟨rfl, f⟩ := H ζ z n π' ((c2 _ _).2 ⟨r, hn, le_trans (Nat.add_le_add_left (uu_le e1 e2) _) o3⟩) o1
  refine ⟨r, o4, fun du tp => ?_⟩
  have := card_sdiff_add_card_inter E (Ag P.p1.x (vz ζ) (π.1, fun r => P.L1.Mp ζ * π.2 r))
  have ha := O.ha
  have m := P.L1.merged (u := P.u0) (v := tb.1) g2 (O.hZ ζ z) O.h2 pn f (P.L1.psi Bw ζ) c g1
    (S := E ∩ Ag P.p1.x (vz ζ) (π.1, fun r => P.L1.Mp ζ * π.2 r)) (e1.mono inter_subset_left) (fun s hs => mem_Ag.2 fun i => by
      have a := mem_Ag.1 (mem_inter.1 hs).2 i
      obtain ⟨p, q, pq⟩ := P.L1.cop' (O.hZ ζ z) (X_sub_C_ne_zero (P.p1.x s)) (by have := O.h2; simp; omega)
      have pq := congrArg (eval (P.p1.x s)) pq
      simp only [vz, eval_mul, eval_add, eval_sub, eval_X, eval_C, sub_self, mul_zero, add_zero, eval_one] at a pq
      linear_combination eval (P.p1.x s) p * a - (eval (P.p1.x s) π.1 * tb.1 s i - eval (P.p1.x s) (π.2 i)) * pq)
    (show P.κp + σ < _ by omega) fun s hs => (e3 s (mem_inter.1 hs).1).2
  have m0 : P.u0 * aeval ζ (derivative (minpoly F ζ)) ≠ 0 := mul_ne_zero O.hu
    ((Algebra.IsSeparable.isSeparable F ζ).aeval_derivative_ne_zero (minpoly.aeval F ζ))
  refine ⟨(P.u0 * aeval ζ (derivative (minpoly F ζ)))⁻¹ • (Ring.inverse (P.L1.el ζ c.2) * aeval (th P.L1.T ζ) G),
    ?_, ?_⟩
  · rw [map_smul, show P.L1.top ζ _ = _ from tp, tc, smul_eq_mul, inv_mul_cancel_left₀ m0]
  · rw [Fit, smul_mul_assoc, mul_assoc, m, mul_smul_comm, inv_smul_smul₀ m0, ← mul_assoc,
      Ring.inverse_mul_cancel _ du, one_mul]
end T3
end CommitFirst
#print axioms CommitFirst.T3.fit_anchored
