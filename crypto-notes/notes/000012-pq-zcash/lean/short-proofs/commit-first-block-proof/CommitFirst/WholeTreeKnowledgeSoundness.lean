import CommitFirst.MergedResidueTheorem

/-! The tree theorem over the merged residue: level 2, naming, the whole tree. -/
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

lemma rd_imp {ε : ℚ} {M : Type} {k : ℕ} {u} {ok} {tv : K} {tv'} (h : Rd (iter ε M k u) ok tv tv') (h0 : 0 ≤ ε) (v) :
    Holds (fun o => ok o.1 → o.2 = tv' o.1 → v = tv) (iter ε M k u v) := by
  by_cases e : v = tv
  · exact (iter_triv h0 _ _ _).mono fun _ _ _ _ => e
  · exact (h.sound v e).mono fun _ a b c => absurd c (a b)

lemma Pr_fst {α β : Type} [Fintype α] [Fintype β] {p : α → Prop} {e : ℚ} (h : Pr p ≤ e) :
    Pr (fun c : α × β => p c.1) ≤ e :=
  (Pr_step p (fun c : α × β => p c.1) (c := 0) le_rfl fun _ k => (Pr_false fun _ => k).le).trans (by rwa [add_zero])

/-- uniform positions -/
theorem Pos.bad (p : Pos F ι C) (a q : ℕ) (ok : ι → Prop) :
    Pr (fun Q : Fin q → C => ¬ Many p.x a ok ∧ ∀ s, p.rng (Q s) ∧ ok (p.ix (Q s))) ≤
      (((a - 1 : ℕ) : ℚ) / Fintype.card C) ^ q := by
  classical
  by_cases e : Many p.x a ok
  · rw [Pr_false fun _ k => k.1 e]; positivity
  refine (Pr_mono fun Q k s => ⟨(k.2 s).1, ?_⟩).trans
    ((query_fields p.rng _ p.inj _ (few e)).trans (by rw [Fintype.card_fin]))
  simp only [mem_image, mem_filter, mem_univ, true_and]
  exact ⟨_, (k.2 s).2, rfl⟩

lemma Pr_gm {q : ℕ} (a a' : Fin q → K) (c c' : K) : Pr (fun g : K => ¬ (a = a' ∧ c = c') ∧
    ∑ s : Fin q, g ^ ((s : ℕ) + 1) * a s + c = ∑ s : Fin q, g ^ ((s : ℕ) + 1) * a' s + c') ≤ q / Fintype.card K := by
  by_cases e : a = a' ∧ c = c'
  · rw [Pr_false fun _ k => k.1 e]; positivity
  refine le_trans (Pr_mono fun gm k => ?_) (Pr_powers (n := q + 1) (a := Fin.cons c a)
    (b := Fin.cons c' a') fun z => e (Fin.cons_injective2 z).symm)
  simpa [Fin.sum_univ_succ, add_comm] using k.2

namespace T3
variable {P : T3 F0 F K U U2 R Re Rl J JE JL Ω ΩE ΩL ι ι2 C C2 X S0 b n l b2 n2 l2 lh}
  (t : C1 F K R J Ω ι b n) (o : Fin P.q → ι) (gm : K)

lemma Lam_tv (om) : P.L2.tv (P.W2 t o gm) om = P.Lam t o gm om := by
  have ya : ∀ a c, P.yof (a + c) = P.yof a + P.yof c := fun a c => map_add P.dy _ _
  have ys : ∀ (r : F) a, P.yof (r • a) = r • P.yof a := fun r a => map_smul P.dy r _
  let f : (Pl (Re ⊕ Rl) b2 n2 → K) →ₗ[F] K :=
    { toFun := P.Lam t o gm
      map_add' := fun a c => by
        simp only [Lam, tG, ya, map_add, eval_add, Pi.add_apply, add_div, mul_add, sum_add_distrib, prj_add]
        ring
      map_smul' := fun r a => by
        simp only [Lam, tG, prj, ys, map_smul, eval_smul, Pi.smul_apply, RingHom.id_apply, smul_div_assoc,
          mul_smul_comm, ← smul_sum, ← smul_add, LinearMap.map_smul_of_tower]
        simp only [smul_eq_mul, map_mul, Algebra.smul_def]
        rw [mul_add, mul_sum]
        simp only [mul_left_comm] }
  show ∑ p, ∑ u, f _ * _ = f om
  conv_rhs => rw [← univ_sum_single om, map_sum]
  refine sum_congr rfl fun p _ => ?_
  conv_rhs => rw [← P.L2.B.e.sum_repr (om p), ← LinearMap.single_apply F, map_sum, map_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [map_smul, map_smul, Algebra.smul_def, mul_comm]; rfl

lemma T1_eq (y i) : P.T1 t 0 i = P.T1 t y i +
    ∑ j, t.c.1 j * (y j / (algebraMap F K (P.p1.x i) - P.P1.ξ t.ω j)) := by
  simp only [T1, Lv.Tv, Pi.zero_apply, sub_zero, sub_div _ (y _), mul_sub, sum_sub_distrib]
  ring

lemma helper {ε6 : ℚ} (h6 : 6 / (Fintype.card K : ℚ) ≤ ε6) (hr : Function.Injective P.r4)
    (hφ : ∀ ω j i, P.φx ω j (P.r4 i) = P.P1.φ ω j i) :
    Rd (hIter ε6 lh) (fun xs => ∀ b, xs b ≠ 0) (∑ s : Fin P.q, gm ^ ((s : ℕ) + 1) * P.T1 t 0 (o s)) (P.endv t o gm) := by
  have := quartic_cube (sumB (Fin P.q) (LinearMap.mul K K)) h6 lh
    (Function.extend P.r4 (fun i s => algebraMap F K (t.tb.1 (o s) i)) 0)
    fun u s => gm ^ ((s : ℕ) + 1) * P.Bx t (P.p1.x (o s)) u
  rw [sum_ext hr (fun i s => algebraMap F K (t.tb.1 (o s) i)) (fun u a => sumB (Fin P.q) (LinearMap.mul K K) a
    fun s => gm ^ ((s : ℕ) + 1) * P.Bx t (P.p1.x (o s)) u) (by simp)] at this
  simp only [fun e : Fin lh → K => sum_ext hr (fun i s => algebraMap F K (t.tb.1 (o s) i))
    (fun c a => t4 e c • a) (by simp)] at this
  simp only [sumB_apply, LinearMap.mul_apply', Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
  rw [sum_comm] at this
  convert this using 2 with s
  swap
  · rfl
  simp only [mul_left_comm _ (gm ^ _), ← mul_sum]
  congr 1
  simp only [T1, Lv.Tv, Bx, Lv.ev, hφ, hr.extend_apply, Pi.zero_apply, sub_zero, mul_zero, map_zero, eval_zero,
    Algebra.smul_def, sum_div, mul_add, mul_sum, sum_add_distrib, mul_div_assoc]
  rw [sum_comm]
  simp only [mul_left_comm]

variable (P) in
/-- premises on level 2 and on the labels from L's tops on -/
structure OKLabels (ε : Eps) (σ t : ℕ) (La kl : ℚ) : Prop where
  h2 : 2 ≤ finrank F K
  hZ : ∀ ζ, P.Zs ζ → Gen F ζ (finrank F K)
  hE : ∀ ω, P.PE.ok ω → ∀ j, Gen F (P.PE.ξ ω j) (finrank F K)
  hL : ∀ ω, P.PL.ok ω → ∀ j, Gen F (P.PL.ξ ω j) (finrank F K)
  het : Gen F P.L2.et (finrank F K)
  hσ : σ < finrank F K
  hu : P.u0 ≠ 0
  pin : ∀ v, PinP (Fin P.η → F) P.PL.ok P.PL.ξ P.PL.φ P.p2.x v P.κ2 P.a2 (finrank F K) σ t ε.eL ε.eg2
  cnt : ∀ v : ι2 → Re → F, Cnt P.p2.x v P.κ2 P.a2 σ t La
  kill : Kill F P.PE.ξ P.PE.φ (P.κ2 + 2 * σ) kl
  hG : ∀ om, (P.dG om).degree < P.κp
  hr : Function.Injective P.r4
  hφ : ∀ ω j i, P.φx ω j (P.r4 i) = P.P1.φ ω j i
  eE : La ^ 2 / 2 * kl ≤ ε.eE
  e1 : 1 / (Fintype.card K : ℚ) ≤ ε.e1
  e6 : 6 / (Fintype.card K : ℚ) ≤ ε.e6
  em : P.q / (Fintype.card K : ℚ) ≤ ε.em
  eQ : (((P.a - 1 : ℕ) : ℚ) / Fintype.card C) ^ P.q ≤ ε.eQ
  ez2 : P.L2.dz P.κ2 σ / (Fintype.card K : ℚ) ≤ ε.ez2
  eQ2 : (((P.a2 - 1 : ℕ) : ℚ) / Fintype.card C2) ^ P.q2 ≤ ε.eQ2

variable (P) in
/-- (E, its pins, y^E) name y -/
def NamesY (σ t : ℕ) (vE : ι2 → Re → F) (ω : ΩE) (yE : JE → K) (y : J → K) : Prop :=
  ∀ (vL : ι2 → Rl → F) (π : PG F (Re ⊕ Rl)) (E : Finset ι2), Red π → nrm P.κ2 π ≤ σ → Tr P.p2.x E → E.card = P.a2 →
    nrm P.κ2 π + (E \ Ag P.p2.x (fun i => Sum.elim (vE i) (vL i)) π).card ≤ t →
    (∀ j, Fit (P.PE.ξ ω j) (Sum.elim (P.PE.φ ω j) 0) (yE j) π) → P.yof (P.L2.arr π) = y

variable {ε : Eps} {σ2 t2 : ℕ} {La2 k2 : ℚ} (O : P.OKLabels ε σ2 t2 La2 k2)
include O
theorem nameE (vE : ι2 → Re → F) : ∃ bad, Pr bad ≤ ε.eE ∧ ∀ ω, P.PE.ok ω → ¬ bad ω → ∀ yE, ∃ y,
    P.NamesY σ2 t2 vE ω yE y := by
  classical
  obtain ⟨Cs, c1, c2⟩ := O.cnt vE
  obtain ⟨bad, b1, b2⟩ := uniq O.kill Cs c1 id fun a h a' h' => cross_deg ((c2 _).1 h).2.1 ((c2 _).1 h').2.1
  refine ⟨bad, b1.trans O.eE, fun ω ok nb yE => ?_⟩
  obtain ⟨π0, H⟩ : ∃ π0, ∀ π ∈ Cs, (∀ j, Fit (P.PE.ξ ω j) (P.PE.φ ω j) (yE j) π) → π = π0 := by
    by_cases e : ∃ π ∈ Cs, ∀ j, Fit (P.PE.ξ ω j) (P.PE.φ ω j) (yE j) π
    · obtain ⟨π0, a1, a2⟩ := e
      exact ⟨π0, fun π h f => PinRoundKnowledge.red_eq ((c2 _).1 h).1 ((c2 _).1 a1).1 (b2 ω nb yE π h π0 a1 f a2)⟩
    · exact ⟨0, fun π h f => absurd ⟨π, h, f⟩ e⟩
  refine ⟨P.dy (P.L2.arr π0), fun vL π E r hn e1 e2 e3 f => ?_⟩
  have p0 := r.1.ne_zero
  obtain ⟨d, -, q1, q2⟩ : ∃ d, Red (early π) ∧ π.1 = d * (early π).1 ∧ ∀ i, π.2 (.inl i) = d * (early π).2 i :=
    Classical.epsilon_spec (p := fun π' : PG F Re => ∃ d, Red π' ∧ π.1 = d * π'.1 ∧
      ∀ i, π.2 (.inl i) = d * π'.2 i) (exists_comm.1 (reduce (π.1, fun i => π.2 (.inl i)) p0))
  obtain ⟨d1, d2, d3, d4⟩ := early_spec (x := P.p2.x) (v := vE) (a := P.a2) (φ := P.PE.φ ω) (y := yE)
    (u0 := (E \ Ag P.p2.x (fun i => Sum.elim (vE i) (vL i)) π).card) (O.hE ω ok) (hn.trans_lt O.hσ) r le_rfl
    (fun j => by simpa [Fit] using f j)
    ⟨(E ∩ Ag P.p2.x (fun i => Sum.elim (vE i) (vL i)) π).image P.p2.x, by
      have := card_sdiff_add_card_inter E (Ag P.p2.x (fun i => Sum.elim (vE i) (vL i)) π)
      rw [card_image_of_injOn (Tr.mono e1 inter_subset_left)]; omega, fun u hu => by
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hu
      exact ⟨_, ⟨i, rfl, fun _ => rfl⟩, mem_Ag.1 (mem_inter.1 hi).2⟩⟩
  rw [← H _ ((c2 _).2 ⟨d1, d2.trans hn, by omega⟩) d4]
  exact congrArg P.dy (funext fun p => P.L2.arr_congr O.het p0 d1.1.ne_zero
    ((nrm_le.1 hn).1.trans_lt O.hσ) ((nrm_le.1 (d2.trans hn)).1.trans_lt O.hσ) (by
      rw [q2]; conv_rhs => rw [q1]
      ring) _)

theorem low_sound {Wit} {gd ac : Prop} {mE : Tb F ι2 Re} {ωE yE y} (ok : P.PE.ok ωE)
    (hE : P.NamesY σ2 t2 mE.1 ωE yE y)
    (hM : ∀ G : F[X], G.degree < P.κp → Many P.p1.x P.a (P.ok1 t y G) → IsUnit (P.L1.el t.ζ t.c.2) →
      P.tG t G = P.tc t → gd → ac → P.Got1 t Wit y G) :
    Holds id (P.low t ε (fun g a got => g → a → got Wit) gd ac mE ωE yE) := by
  choose bad b1 b2 using fun mL : Tb F ι2 Rl => O.pin fun i => Sum.elim (mE.1 i) (mL.1 i)
  refine .round bad b1 fun mL ωL nb => ?_
  split_ifs with okL
  swap
  · exact .ret False.elim
  choose π r hn N using b2 mL ωL okL nb
  refine .round _ (fun yL => (P.p1.bad P.a P.q (P.ok1 t (P.yof (P.L2.arr (π yL))) (P.dG (P.L2.arr (π yL))))).trans
    O.eQ) fun yL Q nQ => ?_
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

variable {σ t1 : ℕ} {εp εg La kl : ℚ} (O1 : P.OK1 σ t1 εp εg La kl) (het : Gen F P.L1.et (finrank F K))
  (e0 : Fintype.card K * εp + (Fintype.card K * La) ^ 2 / 2 * kl ≤ ε.e0)
  (ez : (finrank F K + P.L1.dz P.κ σ) / Fintype.card K + εg ≤ ε.ez) (Wit : X → (Pl R b n → K) → Prop)
  (front : ∀ st om, Holds (fun s => ¬ Wit st om → P.ck s → P.val s ≠ P.L1.tv (P.W s) om) (P.front st))
include O1 het e0 ez front
/-- **The tree protocol with naming.**  The two pin rounds have bad sets that read columns only; off them (table, pins, E, its pins,
y^E) fix one array, before the front's first coin and for every statement; the extractor returns it. -/
theorem named : ∃ (bad : Tb F ι R → Ω → Prop) (badE : Tb F ι2 Re → ΩE → Prop),
    (∀ tb, Pr (bad tb) ≤ ε.e0) ∧ (∀ m, Pr (badE m) ≤ ε.eE) ∧ ∀ tb ω mE ωE yE, P.P1.ok ω → P.PE.ok ωE →
      ¬ bad tb ω → ¬ badE mE ωE → ∃ om, ∀ st,
        Holds id (P.mid ε (fun g a got => g → a → got fun w => w = om ∧ Wit st w) st tb ω mE ωE yE) := by
  choose bad b1 b2 using fit_anchored O1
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
  refine low_sound _ O okE hy fun G g1 g2 g3 g4 g5 g6 => ⟨g2, fun E e1 e2 e3 => ?_⟩
  obtain ⟨k1, k2, k3⟩ := not_not.1 (fun k => nc (.inl ⟨z, k⟩)) G E g1 e1 e2 e3
  exact ⟨_, k1, k2, π, rfl, rfl, by_contra fun w => hs w g5 (hf trivial (by_contra fun k =>
    nc (.inr ⟨g6, k, k3 g3 g4⟩)))⟩

omit O O1 het e0 ez front in
lemma mid_mono {cl cl' : Prop → Prop → (((Pl R b n → K) → Prop) → Prop) → Prop}
    (h : ∀ g a got, (∀ W W', (∀ w, W w → W' w) → got W → got W') → cl g a got → cl' g a got) (st tb ω mE ωE yE) :
    Sim (P.mid ε cl st tb ω mE ωE yE) (P.mid ε cl' st tb ω mE ωE yE) := by
  have r := Sim.ret (h False False (fun _ => False) fun _ _ _ => id)
  refine Sim.bind _ fun _ => Sim.bind _ fun _ => .round fun _ _ => ?_
  split_ifs
  swap; · exact r
  refine .round fun _ _ => ?_
  split_ifs
  swap; · exact r
  refine .round fun _ _ => .round fun _ _ => Sim.bind _ fun _ => Sim.bind _ fun _ => .round fun _ _ => ?_
  split_ifs
  swap; · exact r
  refine .round fun _ _ => .round fun _ _ => .ret (h _ _ _ fun W W' k g => ⟨g.1, fun E a b c => ?_⟩)
  obtain ⟨π, g1, g2, g3, g4⟩ := g.2 E a b c
  refine ⟨π, g1, g2, g3, fun E a b c => ?_⟩
  obtain ⟨π, g1, g2, π', g3, g4⟩ := g4 E a b c
  exact ⟨π, g1, g2, π', g3, k _ g4⟩

/-- **The tree and merged-residue theorems**: round-by-round knowledge of the whole tree after any sound front -/
theorem tree_rbr_knowledge : Holds id (P.tree ε fun st g a got => g → a → got (Wit st)) := by
  obtain ⟨bad, badE, b1, b2, H⟩ := named O O1 het e0 ez Wit front
  refine .round (fun m => bad m.2) (fun m => b1 _) fun m ω nb => ?_
  split_ifs with ok
  swap; · exact .ret False.elim
  refine .round badE b2 fun mE ωE nE => ?_
  split_ifs with okE
  swap; · exact .ret False.elim
  refine .round (fun _ _ => False) (fun _ => (Pr_false (by simp)).le) fun yE _ _ => ?_
  obtain ⟨om, h⟩ := H m.2 ω mE ωE yE ok okE nb nE
  exact (mid_mono (fun g a got k z x y => k _ _ (fun _ w => w.2) (z x y)) _ _ _ _ _ _).holds (h m.1)
end T3
end CommitFirst
#print axioms CommitFirst.T3.named
#print axioms CommitFirst.T3.tree_rbr_knowledge
