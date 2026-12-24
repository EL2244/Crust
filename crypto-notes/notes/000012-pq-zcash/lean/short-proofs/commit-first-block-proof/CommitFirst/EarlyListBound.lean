import CommitFirst.WholeTreeKnowledgeSoundness

/-! The early list.  fit_anchored' and low_sound' are fit_anchored and low_sound with the count of unfitted points and a free threshold. -/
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

/-- the early list: fixed by the table alone -/
def Early (x : ι → F) (v : ι → R → F) (κ σ A : ℕ) (π : PG F R) : Prop := Red π ∧ nrm κ π ≤ σ ∧ A ≤ (Ag x v π).card
theorem johnson {x : ι → F} (hx : Function.Injective x) (v : ι → R → F) {κ σ A : ℕ} (L : Finset (PG F R))
    (h : ∀ π ∈ L, Early x v κ σ A π) (L0 : L.Nonempty) :
    (L.card : ℚ) * (A ^ 2 - Fintype.card ι * (κ + 2 * σ)) ≤ Fintype.card ι * (A - (κ + 2 * σ)) := by
  classical
  choose! S s1 s2 using fun π m => exists_subset_card_eq (h π m).2.2
  have pr : ∀ π ∈ L, ∀ π' ∈ L.erase π, (S π ∩ S π').card ≤ κ + 2 * σ := fun π m π' m' => by
    obtain ⟨ne, m'⟩ := mem_erase.1 m'
    obtain ⟨i, hi⟩ := Function.ne_iff.1 fun c => ne (PinRoundKnowledge.red_eq (h _ m).1 (h _ m').1 c).symm
    refine (Z_deg (x := x)).ge.trans ((natDegree_le_of_dvd (Z_dvd hx.injOn fun s hs => ?_) hi).trans
      (cross_deg (h _ m).2.1 (h _ m').2.1 i))
    rw [cross, eval_sub, eval_mul, eval_mul, ← mem_Ag.1 (s1 _ m (mem_inter.1 hs).1), ← mem_Ag.1 (s1 _ m' (mem_inter.1 hs).2)]
    ring
  let c : ι → ℚ := fun i => ∑ π ∈ L, if i ∈ S π then 1 else 0
  have c1 : ∑ i, c i = L.card * A := by
    rw [sum_comm, sum_congr rfl (g := fun _ => (A : ℚ)) fun π m => by simp [s2 π m]]; simp
  have c2 : ∑ i, c i ^ 2 ≤ L.card * (A + (L.card - 1) * (κ + 2 * σ)) := by
    simp only [c, sq, sum_mul_sum]
    rw [sum_comm, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun π m => ?_
    rw [sum_comm, sum_congr rfl (g := fun π' => ((S π ∩ S π').card : ℚ)) fun π' _ => by
      simp only [ite_zero_mul_ite_zero, mul_one, ← mem_inter, sum_boole, filter_mem_eq_inter, univ_inter], ← add_sum_erase _ _ m, inter_self, s2 π m,
      ← cast_card_erase_of_mem m, ← nsmul_eq_mul]
    exact add_le_add le_rfl (sum_le_card_nsmul _ _ _ fun π' m' => by exact_mod_cast pr π m π' m')
  have := sq_sum_le_card_mul_sum_sq (s := univ) (f := c)
  rw [c1, card_univ] at this
  have p : (0 : ℚ) < L.card := by exact_mod_cast L0.card_pos
  refine le_of_mul_le_mul_left ?_ p
  have := this.trans (mul_le_mul_of_nonneg_left c2 (by positivity))
  linarith
lemma and6 {α β : Type} {a b c d p q : α → β → Prop} (h : ∀ x y, a x y → b x y → c x y → d x y → p x y ∧ q x y) :
    (∀ x y, a x y → b x y → c x y → d x y → p x y) ∧ ∀ x y, a x y → b x y → c x y → d x y → q x y :=
  ⟨fun x y i j k l => (h x y i j k l).1, fun x y i j k l => (h x y i j k l).2⟩
namespace T3
variable (P : T3 F0 F K U U2 R Re Rl J JE JL Ω ΩE ΩL ι ι2 C C2 X S0 b n l b2 n2 l2 lh)
def Few (u : ℕ) (t : C1 F K R J Ω ι b n) (y : J → K) (π : PG F R) : Prop :=
  ∀ (G : F[X]) (E : Finset ι), G.degree < P.κp → Tr P.p1.x E → E.card = P.a → (∀ i ∈ E, P.ok1 t y G i) →
    (E \ Ag P.p1.x t.tb.1 π).card ≤ u
variable {P}
theorem fit_anchored' {σ t : ℕ} {εp εg La kl : ℚ} (O : P.OK1 σ t εp εg La kl) (tb : Tb F ι R) :
    ∃ bad, Pr bad ≤ Fintype.card K * εp + (Fintype.card K * La) ^ 2 / 2 * kl ∧ ∀ ω, P.P1.ok ω → ¬ bad ω →
      ∀ y, ∃ π : PG F R, π.1 ≠ 0 ∧ nrm P.κ π ≤ σ ∧ ∀ Bw h,
        Pr (fun c : K × (J → K) × (Fin b → K) => P.Zs c.1 ∧ ¬ (P.Back1 ⟨tb, ω, Bw, h, c.1, c.2⟩ y π ∧
          P.Few t ⟨tb, ω, Bw, h, c.1, c.2⟩ y π)) ≤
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
  refine k (and6 fun G E g1 e1 e2 e3 => ?_)
  obtain ⟨g, s1, s2⟩ := P.L1.shift (y := y) (φ := P.P1.φ ω) (u := P.u0) g2 (P.L1.Mp ζ) (P.L1.psi Bw ζ) c
  obtain ⟨o1, -, o3, o4⟩ := not_not.1 fun o => nk ⟨fun _ => G + g, E, fun _ => (degree_add_le _ _).trans_lt
    (max_lt g1 (s1.trans_le (by rw [(md ζ z).1]; exact_mod_cast Nat.le_add_left _ _))), e1, e2,
    fun s hs _ => by rw [eval_add, (e3 s hs).2]; exact (s2 _ _).symm, o⟩
  obtain ⟨rfl, f⟩ := H ζ z n π' ((c2 _ _).2 ⟨r, hn, le_trans (Nat.add_le_add_left (uu_le e1 e2) _) o3⟩) o1
  have sub : Ag P.p1.x (vz ζ) (π.1, fun r => P.L1.Mp ζ * π.2 r) ⊆ Ag P.p1.x tb.1 π := fun s hs => mem_Ag.2 fun i => by
    have a := mem_Ag.1 hs i
    obtain ⟨p, q, pq⟩ := P.L1.cop' (O.hZ ζ z) (X_sub_C_ne_zero (P.p1.x s)) (by have := O.h2; simp; omega)
    have pq := congrArg (eval (P.p1.x s)) pq
    simp only [vz, eval_mul, eval_add, eval_sub, eval_X, eval_C, sub_self, mul_zero, add_zero, eval_one] at a pq
    linear_combination eval (P.p1.x s) p * a - (eval (P.p1.x s) π.1 * tb.1 s i - eval (P.p1.x s) (π.2 i)) * pq
  refine ⟨⟨r, o4, fun du tp => ?_⟩, (card_le_card (sdiff_subset_sdiff Subset.rfl sub)).trans (by omega)⟩
  have := card_sdiff_add_card_inter E (Ag P.p1.x (vz ζ) (π.1, fun r => P.L1.Mp ζ * π.2 r))
  have ha := O.ha
  have m := P.L1.merged (u := P.u0) (v := tb.1) g2 (O.hZ ζ z) O.h2 pn f (P.L1.psi Bw ζ) c g1
    (S := E ∩ Ag P.p1.x (vz ζ) (π.1, fun r => P.L1.Mp ζ * π.2 r)) (e1.mono inter_subset_left) (inter_subset_right.trans sub)
    (show P.κp + σ < _ by omega) fun s hs => (e3 s (mem_inter.1 hs).1).2
  have m0 : P.u0 * aeval ζ (derivative (minpoly F ζ)) ≠ 0 := mul_ne_zero O.hu
    ((Algebra.IsSeparable.isSeparable F ζ).aeval_derivative_ne_zero (minpoly.aeval F ζ))
  refine ⟨(P.u0 * aeval ζ (derivative (minpoly F ζ)))⁻¹ • (Ring.inverse (P.L1.el ζ c.2) * aeval (th P.L1.T ζ) G),
    ?_, ?_⟩
  · rw [map_smul, show P.L1.top ζ _ = _ from tp, tc, smul_eq_mul, inv_mul_cancel_left₀ m0]
  · rw [Fit, smul_mul_assoc, mul_assoc, m, mul_smul_comm, inv_smul_smul₀ m0, ← mul_assoc,
      Ring.inverse_mul_cancel _ du, one_mul]

variable (t : C1 F K R J Ω ι b n) {ε : Eps} {σ2 t2 : ℕ} {La2 k2 : ℚ} (O : P.OKLabels ε σ2 t2 La2 k2)
include O
theorem low_sound' {a' : ℕ} (hQ : (((a' - 1 : ℕ) : ℚ) / Fintype.card C) ^ P.q ≤ ε.eQ) {Wit} {gd ac : Prop} {mE : Tb F ι2 Re} {ωE yE y} (ok : P.PE.ok ωE)
    (hE : P.NamesY σ2 t2 mE.1 ωE yE y)
    (hM : ∀ G : F[X], G.degree < P.κp → Many P.p1.x a' (P.ok1 t y G) → IsUnit (P.L1.el t.ζ t.c.2) →
      P.tG t G = P.tc t → gd → ac → P.Got1 t Wit y G) :
    Holds id (P.low t ε (fun g a got => g → a → got Wit) gd ac mE ωE yE) := by
  choose bad b1 b2 using fun mL : Tb F ι2 Rl => O.pin fun i => Sum.elim (mE.1 i) (mL.1 i)
  refine .round bad b1 fun mL ωL nb => ?_
  split_ifs with okL
  swap
  · exact .ret False.elim
  choose π r hn N using b2 mL ωL okL nb
  refine .round _ (fun yL => (P.p1.bad a' P.q (P.ok1 t (P.yof (P.L2.arr (π yL))) (P.dG (P.L2.arr (π yL))))).trans
    hQ) fun yL Q nQ => ?_
  replace r := r yL; replace hn := hn yL; replace N := N yL
  generalize π yL = π at *
  set o := fun s => P.p1.ix (Q s) with ho
  set om := P.L2.arr π with hom
  refine .round (fun Ts gm => ¬ (∑ s : Fin P.q, gm ^ ((s : ℕ) + 1) * Ts s =
      ∑ s : Fin P.q, gm ^ ((s : ℕ) + 1) * P.T1 t 0 (o s) → P.v2 t o gm Ts = P.Lam t o gm om →
      (∀ s, (P.dG om).eval (P.p1.x (o s)) = P.Mx t (o s) * prj F P.u0 (P.T1 t (P.yof om) (o s))) ∧
        P.tG t (P.dG om) = P.tc t)) (fun Ts => le_trans ?_ O.em) fun Ts gm ng => ?_
  · by_cases e : Ts = fun s => P.T1 t 0 (o s)
    · refine le_trans (Pr_mono fun g k => ⟨fun z => k fun _ _ => ⟨fun s => ?_, z.2.symm⟩,
        by_contra fun z => k fun _ a => absurd a z⟩) (Pr_gm (fun s => algebraMap F K (P.Mx t (o s) * prj F P.u0 (Ts s)))
          (fun s => algebraMap F K ((P.dG om).eval (P.p1.x (o s)) + P.Mx t (o s) * prj F P.u0 (∑ j, t.c.1 j *
            (P.yof om j / (algebraMap F K (P.p1.x (o s)) - P.P1.ξ t.ω j))))) (P.tc t) (P.tG t (P.dG om)))
      have := (algebraMap F K).injective (congrFun z.1 s)
      simp only [e, T1_eq t (P.yof om), prj_add] at this
      linear_combination -this
    · exact le_trans (Pr_mono fun g k => ⟨fun z => e z.1, by_contra fun z => k fun a =>
        absurd (congrArg (· + 0) a) z⟩) (Pr_gm Ts (fun s => P.T1 t 0 (o s)) 0 0)
  refine (rd_imp (helper t o gm O.e6 O.hr O.hφ) (le_trans (by positivity) O.e6) _).bind fun e he => ?_
  refine (rd_imp (P.L2.rd O.e1 (P.W2 t o gm) om) (le_trans (by positivity) O.e1) _).bind fun f hf => ?_
  refine .round _ (fun h => (P.L2.fold O.het r.1.ne_zero hn O.hσ (fun p => P.L2.B.wt f.1 (P.W2 t o gm p)) h f.2).trans
    O.ez2) fun h ζ nz => ?_
  split_ifs with z
  swap
  · exact .ret False.elim
  refine .round _ (fun y' => P.L2.coin (ξ := P.ξ2 ωE ωL) (φ := P.φ2 ωE ωL) (y := Sum.elim yE yL) N .inr
    (fun _ => ⟨rfl, rfl, rfl⟩) (Sum.rec (O.hE _ ok) (O.hL _ okL)) (O.hZ ζ z) O.h2 O.hu
    (P.L2.psi (fun p => P.L2.B.wt f.1 (P.W2 t o gm p)) ζ) y') fun y' c nc => ?_
  refine .round _ (fun z => (P.p2.bad P.a2 P.q2 fun i => mE.2 i ∧ mL.2 i ∧ ∀ k, (z k).eval (P.p2.x i) =
    prj F P.u0 (P.L2.Tv (P.ξ2 ωE ωL) (P.φ2 ωE ωL) (Sum.elim yE yL) ζ
      (P.L2.psi (fun p => P.L2.B.wt f.1 (P.W2 t o gm p)) ζ) y' (c k) (P.p2.x i)
        (Sum.elim (mE.1 i) (mL.1 i)))).trans O.eQ2) fun z Q2 n2 => .ret ?_
  rintro ⟨g0, g1, g2, g3, g4⟩ ⟨a0, a1, a2, a3, a4, a5, a6⟩
  refine ⟨by_contra fun k => n2 ⟨k, fun s => ⟨g4 s, a6 s⟩⟩, fun E e1 e2 e3 => ?_⟩
  obtain ⟨o1, o2, o3, o4⟩ := not_not.1 fun k => nc ⟨z, E, a5, e1, e2, fun s hs => (e3 s hs).2.2, k⟩
  obtain rfl := hE mL.1 π E r hn e1 e2 o3 fun j => o1 (.inl j)
  obtain ⟨k1, k2⟩ := not_not.1 ng (he g3 a2) ((hf trivial (by_contra fun k => nz ⟨a3, k, y', a4, o2⟩)).trans
    (Lam_tv t o gm om))
  exact ⟨π, r, o4, hM _ (O.hG _) (by_contra fun k => nQ ⟨k, fun s => ⟨g2 s, a1 s, k1 s⟩⟩) g1 k2 g0 a0⟩

/-- **The early list.**  If the label of the first query round is read at A + t, the named table lies in the early list. -/
theorem early {σ t1 A : ℕ} {εp εg La kl : ℚ} (O1 : P.OK1 σ t1 εp εg La kl) (het : Gen F P.L1.et (finrank F K))
    (e0 : Fintype.card K * εp + (Fintype.card K * La) ^ 2 / 2 * kl ≤ ε.e0)
    (ez : (finrank F K + P.L1.dz P.κ σ) / Fintype.card K + εg ≤ ε.ez) (Wit : X → (Pl R b n → K) → Prop)
    (front : ∀ st om, Holds (fun s => ¬ Wit st om → P.ck s → P.val s ≠ P.L1.tv (P.W s) om) (P.front st))
    (hA : P.a ≤ A + t1) (hQ : (((A + t1 - 1 : ℕ) : ℚ) / Fintype.card C) ^ P.q ≤ ε.eQ) :
    ∃ (bad : Tb F ι R → Ω → Prop) (badE : Tb F ι2 Re → ΩE → Prop),
    (∀ tb, Pr (bad tb) ≤ ε.e0) ∧ (∀ m, Pr (badE m) ≤ ε.eE) ∧ ∀ tb ω mE ωE yE, P.P1.ok ω → P.PE.ok ωE →
      ¬ bad tb ω → ¬ badE mE ωE → ∃ om, ∀ st, Holds id (P.mid ε (fun g a got => g → a → got fun w =>
        (w = om ∧ Wit st w) ∧ ∃ π, Early P.p1.x tb.1 P.κ σ A π ∧ w = P.L1.arr π) st tb ω mE ωE yE) := by
  choose bad b1 b2 using fit_anchored' O1
  choose badE c1 c2 using fun m : Tb F ι2 Re => nameE O m.1
  refine ⟨bad, badE, fun tb => (b1 tb).trans e0, c1, fun tb ω mE ωE yE ok okE nb nE => ?_⟩
  obtain ⟨y, hy⟩ := c2 mE ωE okE nE yE
  obtain ⟨π, p0, pn, H⟩ := b2 tb ω ok nb y
  refine ⟨P.L1.arr π, fun st => (front st (P.L1.arr π)).bind fun s hs => (rd_imp (P.L1.rd O.e1 (P.W s) (P.L1.arr π))
    (le_trans (by positivity) O.e1) _).bind fun f hf => ?_⟩
  have fo := fun h => Pr_fst (β := (J → K) × (Fin b → K))
    (P.L1.fold het p0 pn O1.hσ (fun p => P.L1.B.wt f.1 (P.W s p)) h f.2)
  refine .round _ (fun h => (Pr_or (H (fun p => P.L1.B.wt f.1 (P.W s p)) h) (fo h)).trans
    (le_trans (le_of_eq (by ring)) ez)) fun h c nc => ?_
  split_ifs with z
  swap
  · exact .ret False.elim
  refine low_sound' _ O hQ okE hy fun G g1 ⟨E', d1, d2, d3⟩ g3 g4 g5 g6 => ⟨?_, fun E e1 e2 e3 => ?_⟩
  · obtain ⟨E, a1, a2⟩ := exists_subset_card_eq (hA.trans d2.ge)
    exact ⟨E, d1.mono a1, a2, fun i m => d3 i (a1 m)⟩
  obtain ⟨b, fw⟩ := not_not.1 fun k => nc (.inl ⟨z, k⟩)
  obtain ⟨k1, k2, k3⟩ := b G E g1 e1 e2 e3
  refine ⟨_, k1, k2, π, rfl, ⟨rfl, by_contra fun w => hs w g5 (hf trivial (by_contra fun k =>
    nc (.inr ⟨g6, k, k3 g3 g4⟩)))⟩, π, ⟨⟨k1.1, ?_⟩, pn, not_lt.1 fun lt => ?_⟩, rfl⟩
  · obtain ⟨a, d, h⟩ := k1.2
    exact ⟨a, fun i => d i * P.L1.Mp c.1, by simpa only [mul_assoc] using h⟩
  · have := card_sdiff_add_card_inter E' (Ag P.p1.x tb.1 π)
    have := card_le_card (inter_subset_right (s₁ := E') (s₂ := Ag P.p1.x tb.1 π))
    have := O1.ha
    obtain ⟨V, v1, v2⟩ := exists_subset_card_eq (s := E' \ Ag P.p1.x tb.1 π) (n := t1 + 1) (by omega)
    obtain ⟨E, a1, a2, a3⟩ := exists_subsuperset_card_eq (n := P.a) (v1.trans sdiff_subset) (by omega) (by omega)
    have := (card_le_card fun i m => mem_sdiff.2 ⟨a1 m, (mem_sdiff.1 (v1 m)).2⟩).trans
      (fw G E g1 (d1.mono a2) a3 fun i m => d3 i (a2 m))
    omega
end T3
end CommitFirst
#print axioms CommitFirst.johnson
#print axioms CommitFirst.T3.early
