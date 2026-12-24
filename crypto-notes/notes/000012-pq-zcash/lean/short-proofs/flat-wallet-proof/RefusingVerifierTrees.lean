import FlatFrontBackJoin
import AbstractFrontBackEnd

/-! The last back-end step with the y terms outside the fold and the B side on the whole cube; trees that show
V's refusals (completeness of the same checks); hypotheses on the places of θ. -/
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts Pt Fold XP
open UniformProbability (Pr Pr_mono Pr_false Pr_nonneg)
namespace XP
variable {F ι R J K Im Ω X St H Qs : Type} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [Fintype R]
  [Fintype J] [DecidableEq J] [Field K] [Algebra F K] [Fintype K] [Fintype Im] [DecidableEq Im]
  [Fintype Ω] [Fintype Qs] {b : ℕ} {P : XP F R J K Im Ω X St H Qs b} (Φ : P.Form) (η κ : ℕ)
variable (ι) in
/-- xtree whose leaf also reads 'not refused' = rs s ∧ rq q -/
noncomputable def Form.xtreeR (rs : St → Prop) (rq : Qs → Prop) (a : ℕ) (εp εζ εg εQ : ℚ)
    (cl : X → Prop → Prop → PG F R → Prop) : Pt Prop :=
  .round εp (X × (ι → F) × (ι → R → F) × (ι → Prop)) Ω inferInstance fun m ω =>
  .round 0 (J → K) Unit inferInstance fun y0 _ =>
  (P.mid m.1 ω y0).bind fun s =>
  .round εζ H P.Zs inferInstance fun h ζ =>
  .round εg (Rt P.T ζ.1) (P.Coin η ζ.1) inferInstance fun y' c =>
  .round εQ (Fin κ → Fin η → F) Qs inferInstance fun z q =>
  let ok := fun i => m.2.2.2 i ∧ Φ.col η κ ω y0 s ζ.1 y' c z (m.2.1 i) (m.2.2.1 i)
  .ret (cl m.1 (rs s ∧ rq q) (((P.hp h).natDegree ≤ P.dh ∧ P.ck m.1 s h) ∧ Φ.lam s ζ.1 y' = (P.hp h).eval ζ.1 ∧
      ∀ u ∈ P.pos q, ∃ i, m.2.1 i = u ∧ ok i)
    (ext m.2.1 m.2.2.1 κ a (Wk m.2.1 m.2.2.1 (P.ξ ω) (P.φ ω) y0 (th P.T ζ.1) (Φ.ψ s ζ.1) y'
      (LinearMap.funLeft F F P.im)) ok))

theorem xtreeR_eq (rs rq a εp εζ εg εQ cl) : Φ.xtreeR ι η κ rs rq a εp εζ εg εQ (fun st _ => cl st) =
    Φ.xtree ι η κ a εp εζ εg εQ cl := rfl
variable {Φ η κ}
open Classical in
theorem xtreeR_complete (O : Φ.OK κ) {rs rq a} {εp εζ εg εQ : ℚ} (hκ : 1 ≤ κ) (hξ : ∀ ω j, Gen F (P.ξ ω j) 2)
    (hZ : ∀ ζ ∈ P.Zs, Gen F (th P.T ζ) 2) (x : ι → F) (hpos : ∀ q, rq q → ∀ u ∈ P.pos q, ∃ i, x i = u)
    (st0 : X) (f : R → Fin b → F[X]) (hf : ∀ i, (asmX P.T P.Xc (f i)).natDegree ≤ κ)
    (hm : ∀ i, (asmX P.T P.Xc (f (P.im i))).coeff κ = 0)
    (hmid : ∀ ω y0, Wins (fun s => ∃ h, P.hp h = ∑ i, ∑ c, P.Bh s i c * (f i c).map (algebraMap F K) ∧
      (P.hp h).natDegree ≤ P.dh ∧ (rs s → P.ck st0 s h)) (P.mid st0 ω y0)) :
    Wins id (Φ.xtreeR ι η κ rs rq a εp εζ εg εQ fun st good acc _ => good → st = st0 ∧ acc) := by
  refine Sim.wins ?_ (xtree_complete (ι := ι) (η := η) (a := a) (εp := εp) (εζ := εζ) (εg := εg) (εQ := εQ)
    (P := { P with ck := fun st s h => rs s → P.ck st s h, pos := fun q => if rq q then P.pos q else ∅ })
    (Φ := ⟨Φ.1, Φ.2, Φ.3⟩) ⟨O.1, O.2⟩ hκ hξ hZ x (fun q u e => ?_) st0 f hf hm hmid)
  · refine .round fun m ω => .round fun y0 _ => Sim.bind _ fun s => .round fun h ζ =>
      .round fun y' c => .round fun z q => .ret ?_
    exact fun k g => ⟨k.1, ⟨k.2.1.1, k.2.1.2 g.1⟩, k.2.2.1, fun u hu => k.2.2.2 u (by simpa only [g.2, ite_true] using hu)⟩
  · by_cases c : rq q
    · exact hpos q c u (by simpa only [c, ite_true] using e)
    · simp [c] at e
end XP
section
variable {F ι R J K Ω X St H Qs : Type} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [Fintype R]
  [Fintype J] [DecidableEq J] [Field K] [Algebra F K] [Fintype K]
  [Fintype Ω] [Fintype Qs] {b q lh : ℕ} (P : XP F R J K (Fin 0) Ω X St H Qs b)
  (pr : K →ₗ[F] F) (pt : Qs → Fin q → F) (r4 : R → Fin lh → Fin 4)
  (Bx : Ω → (J → K) → St → ∀ ζ : K, Rt P.T ζ → (J → K) × Rt P.T ζ → F → (Fin lh → Fin 4) → K)
namespace XP
variable (ι) in
open Classical in
/-- the last back-end step: y terms outside the fold, B side on the whole cube; gd s = the front did not refuse -/
noncomputable def ytree (gd : St → Prop) (κ a : ℕ) (εp εζ εg εQ εm ε6 : ℚ) (cl : X → Prop → Prop → PG F R → Prop) : Pt Prop :=
  .round εp (X × (ι → F) × (ι → R → F) × (ι → Prop)) Ω inferInstance fun m ω =>
  .round 0 (J → K) Unit inferInstance fun y0 _ =>
  (P.mid m.1 ω y0).bind fun s =>
  .round εζ H K inferInstance fun h ζ => if ζ ∈ P.Zs then
  .round εg (Rt P.T ζ) ((J → K) × Rt P.T ζ) inferInstance fun y' c =>
  .round εQ (Fin κ → F) Qs inferInstance fun z Q =>
  .round εm ((Fin q → ι) × (Fin q → K)) K inferInstance fun o gm =>
  (hIter ε6 lh (∑ t : Fin q, gm ^ ((t : ℕ) + 1) * o.2 t -
    ∑ t : Fin q, gm ^ ((t : ℕ) + 1) * P.Cv ω y0 s ζ y' c (pt Q t) none)).bind fun e =>
  .ret (cl m.1 (gd s ∧ ∀ β, e.1 β ≠ 0)
    (((P.hp h).natDegree ≤ P.dh ∧ P.ck m.1 s h) ∧ P.la ζ y' = (P.hp h).eval ζ ∧
      (∀ t, m.2.1 (o.1 t) = pt Q t ∧ m.2.2.2 (o.1 t) ∧ ∑ d : Fin κ, pt Q t ^ (d : ℕ) * z d = pr (o.2 t)) ∧
      e.2 = ∑ t : Fin q, (∑ i, t4 e.1 (r4 i) * algebraMap F K (m.2.2.1 (o.1 t) i)) *
        ∑ u, t4 e.1⁻¹ u * (gm ^ ((t : ℕ) + 1) * Bx ω y0 s ζ y' c (pt Q t) u))
    (ext m.2.1 m.2.2.1 κ a (Wk m.2.1 m.2.2.1 (P.ξ ω) (P.φ ω) y0 (th P.T ζ) (P.psi s ζ) y'
      (LinearMap.funLeft F F P.im)) fun i => m.2.2.2 i ∧
        ∑ d : Fin κ, m.2.1 i ^ (d : ℕ) * z d = pr (P.Tv ω y0 s ζ y' c (m.2.1 i) (m.2.2.1 i))))
  else .ret (cl m.1 False False (1, 0))
variable {pr pt r4 Bx}
lemma helperY {ε6 : ℚ} (h6 : 6 / (Fintype.card K : ℚ) ≤ ε6) (hr : Function.Injective r4)
    (hB : ∀ ω y0 s ζ y' c x i, Bx ω y0 s ζ y' c x (r4 i) = P.Cv ω y0 s ζ y' c x (some i)) (ω y0 s ζ y' c)
    (x : Fin q → F) (w : Fin q → R → F) (gm : K) :
    Rd (hIter ε6 lh) (fun xs => ∀ b, xs b ≠ 0) (∑ t : Fin q, gm ^ ((t : ℕ) + 1) * P.Tv ω y0 s ζ y' c (x t) (w t) -
      ∑ t : Fin q, gm ^ ((t : ℕ) + 1) * P.Cv ω y0 s ζ y' c (x t) none)
      fun e => ∑ t : Fin q, (∑ i, t4 e (r4 i) * algebraMap F K (w t i)) *
        ∑ u, t4 e⁻¹ u * (gm ^ ((t : ℕ) + 1) * Bx ω y0 s ζ y' c (x t) u) := by
  have := quartic_cube (sumB (Fin q) (LinearMap.mul K K)) h6 lh
    (Function.extend r4 (fun i t => algebraMap F K (w t i)) 0)
    fun u t => gm ^ ((t : ℕ) + 1) * Bx ω y0 s ζ y' c (x t) u
  rw [sum_ext hr (fun i t => algebraMap F K (w t i)) (fun u a => sumB (Fin q) (LinearMap.mul K K) a
    fun t => gm ^ ((t : ℕ) + 1) * Bx ω y0 s ζ y' c (x t) u) (by simp)] at this
  simp only [fun e : Fin lh → K => sum_ext hr (fun i t => algebraMap F K (w t i)) (fun c a => t4 e c • a) (by simp)] at this
  simp only [sumB_apply, LinearMap.mul_apply', Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hB] at this
  rw [sum_comm] at this
  convert this using 1
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [Tv_eq, Fintype.sum_option]
  simp only [Option.elim, map_one, one_mul, mul_add, add_sub_cancel_left, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
theorem ytree_sound {gd} {κ a : ℕ} {εp εg εQ εm ε6 : ℚ} (hpr : pr ≠ 0) (hr : Function.Injective r4)
    (hB : ∀ ω y0 s ζ y' c x i, Bx ω y0 s ζ y' c x (r4 i) = P.Cv ω y0 s ζ y' c x (some i))
    (hpos : ∀ Q u, u ∈ P.pos Q ↔ ∃ t, pt Q t = u) (h6 : 6 / (Fintype.card K : ℚ) ≤ ε6)
    {d : ℚ} (hd : 0 ≤ d) (hm : q / (Fintype.card K : ℚ) ≤ εm) (Wit : X → PG F R → Prop)
    (h : Holds id (P.reduced.xtree ι 1 κ a εp (d / P.Zs.card) εg εQ fun st acc π => acc → Wit st π)) :
    Holds id (P.ytree ι pr pt r4 Bx gd κ a εp (d / Fintype.card K) εg εQ εm ε6
      fun st good acc π => good → acc → Wit st π) := by
  obtain ⟨g, g1, g2⟩ := P.recoin hpr κ
  cases h with | round b1 p1 h => ?_
  refine .round b1 p1 fun m ω n => ?_
  cases h m ω n with | round b2 p2 h => ?_
  refine .round b2 p2 fun y0 u n => (h y0 u n).bind_imp fun s h => ?_
  cases h with | round b3 p3 h => ?_
  refine .round _ (fun m => Pr_rej P.Zs (b3 m) hd (p3 m)) fun hh ζ n => ?_
  split_ifs with hζ
  swap
  · exact .ret False.elim
  cases h hh ⟨ζ, hζ⟩ (fun k => n ⟨hζ, k⟩) with | round b4 p4 h => ?_
  refine .round (fun y' c => b4 y' (g ζ c)) (fun y' => (Pr_bij (g1 ζ) _).le.trans (p4 y')) fun y' c n => ?_
  cases h y' _ n with | round b5 p5 h => ?_
  refine .round (fun z => b5 fun t _ => z t) (fun z => p5 _) fun z Q n => ?_
  cases h _ Q n with | ret h => ?_
  simp only [g2, id] at h
  let tv : (Fin q → ι) → Fin q → K := fun o t => P.Tv ω y0 s ζ y' c (pt Q t) (m.2.2.1 (o t))
  refine .round (fun o gm => o.2 ≠ tv o.1 ∧ ∑ t : Fin q, gm ^ ((t : ℕ) + 1) * o.2 t =
    ∑ t : Fin q, gm ^ ((t : ℕ) + 1) * tv o.1 t) (fun o => le_trans ?_ hm) fun o gm n => ?_
  · by_cases e : o.2 = tv o.1
    · rw [Pr_false fun _ k => k.1 e]; positivity
    refine le_trans (Pr_mono fun gm k => ?_) (Pr_powers (n := q + 1) (a := Fin.cons 0 o.2)
      (b := Fin.cons 0 (tv o.1)) fun z => e (Fin.cons_right_injective _ z))
    simpa [Fin.sum_univ_succ] using k.2
  by_cases e : o.2 = tv o.1
  · refine (iter_triv (le_trans (by positivity) h6) _ _ _).bind fun _ _ => .ret fun _ k =>
      h ⟨k.1, k.2.1, fun u hu => ?_⟩
    obtain ⟨t, rfl⟩ := (hpos Q u).1 hu
    obtain ⟨k1, k2, k3⟩ := k.2.2.1 t
    exact ⟨o.1 t, k1, k2, by rw [k1, k3, e]⟩
  · exact ((P.helperY h6 hr hB ω y0 s ζ y' c (pt Q) (fun t => m.2.2.1 (o.1 t)) gm).sound _
      fun k => n ⟨e, sub_left_injective k⟩).bind fun _ k => .ret fun a b => absurd b.2.2.2 (k a.2)
theorem ytree_complete {gd} {κ a : ℕ} {εp εg εQ εm ε6 εζ εζ' : ℚ} (hpr : pr ≠ 0) (hr : Function.Injective r4)
    (hB : ∀ ω y0 s ζ y' c x i, Bx ω y0 s ζ y' c x (r4 i) = P.Cv ω y0 s ζ y' c x (some i))
    (hpos : ∀ Q u, u ∈ P.pos Q ↔ ∃ t, pt Q t = u) (h6 : 6 / (Fintype.card K : ℚ) ≤ ε6) (st0 : X) [Nonempty ι]
    (h : Wins id (P.reduced.xtreeR ι 1 κ gd (fun _ => True) a εp εζ εg εQ fun st good acc _ => good → st = st0 ∧ acc)) :
    Wins id (P.ytree ι pr pt r4 Bx gd κ a εp εζ' εg εQ εm ε6 fun st good acc _ => good → st = st0 ∧ acc) := by
  obtain ⟨g, g1, g2⟩ := P.recoin hpr κ
  cases h with | round m h => ?_
  refine .round m fun ω => ?_
  cases h ω with | round y0 h => ?_
  refine .round y0 fun u => (h u).bind_imp fun s h => ?_
  cases h with | round hh h => ?_
  refine .round hh fun ζ => ?_
  split_ifs with hζ
  swap
  · exact .ret False.elim
  cases h ⟨ζ, hζ⟩ with | round y' h => ?_
  refine .round y' fun c => ?_
  cases h (g ζ c) with | round z h => ?_
  refine .round (fun t => z t 0) fun Q => ?_
  cases h Q with | ret h => ?_
  by_cases k : gd s
  swap
  · exact .round (Classical.arbitrary _) fun _ => (iter_triv' _ _ _).bind fun _ _ => .ret fun a => absurd a.1 k
  replace h := h ⟨k, trivial⟩
  simp only [g2] at h
  choose o o1 o2 o3 using fun t => h.2.2.2 _ ((hpos Q _).2 ⟨t, rfl⟩)
  refine .round (o, fun t => P.Tv ω y0 s ζ y' c (pt Q t) (m.2.2.1 (o t))) fun gm =>
    (P.helperY h6 hr hB ω y0 s ζ y' c (pt Q) (fun t => m.2.2.1 (o t)) gm).compl.bind fun e k =>
      .ret fun a => ⟨h.1, h.2.1, h.2.2.1, fun t => ⟨o1 t, o2 t, ?_⟩, k a.2⟩
  have := o3 t
  rwa [o1 t] at this
end XP
end

namespace FD
variable {F0 F ι R J K Ω X S0 Qs U : Type} [Field F0] [Field F] [Fintype F] [Fintype ι] [DecidableEq ι]
  [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J] [Field K] [Algebra F K] [Fintype K]
  [Fintype Ω] [Fintype Qs] [Algebra F0 K] [Fintype U] [DecidableEq U]
  {b n l : ℕ} (D : FD F0 F R J K Ω X S0 Qs U b n l)

variable {q lh κ a D' D1 σ0 : ℕ} {εp εg εQ εm ε6 : ℚ} {pr : K →ₗ[F] F} {pt : Qs → Fin q → F}
  {r4 : R → Fin lh → Fin 4} (hpr : pr ≠ 0) (hr : Function.Injective r4)
  (hpos : ∀ Q u, u ∈ D.P0.pos Q ↔ ∃ t, pt Q t = u) (h1 : 1 / (Fintype.card K : ℚ) ≤ D.ε1)
  (h6 : 6 / (Fintype.card K : ℚ) ≤ ε6)
include hpr hr hpos h1 h6
theorem walletSound {gd Bx} (hB : ∀ ω y0 s ζ y' c x i, Bx ω y0 s ζ y' c x (r4 i) = D.xp.Cv ω y0 s ζ y' c x (some i))
    (hm : q / (Fintype.card K : ℚ) ≤ εm) (het : Gen F D.et D1) (hσ : σ0 < D1)
    (Wit : X → (R × Fin b × Fin n → K) → Prop)
    (hpin : ∀ (x : ι → F) v, SampledLists.PinOK (Fin 1 → F) D.P0.ξ D.P0.φ x v κ a D' σ0 εp εg) (hD : 2 ≤ D')
    (hZ : ∀ ζ ∈ D.P0.Zs, Gen F (th D.P0.T ζ) D')
    (front : ∀ st ω y w, Holds (fun s => ¬ Wit st (D.sym w) → D.P0.ck st s () → D.val s ≠ D.tv s w)
      (D.P0.mid st ω y))
    (hQ : ∀ A : Finset F, A.card < a → Pr (fun Q => D.P0.pos Q ⊆ A) ≤ εQ) (hQ0 : 0 ≤ εQ) :
    Holds id (D.xp.ytree ι pr pt r4 Bx gd κ a εp
      (((max D.P0.dh (D.P0.dB + κ / b) + σ0 : ℕ) : ℚ) / Fintype.card K) εg εQ εm ε6
      fun st good acc π => good → acc → Wit st (D.sym (Om D.P0.T D.P0.Xc D.t0 π))) := by
  refine D.xp.ytree_sound hpr hr hB hpos h6 (by positivity) hm _
    (rbr_knowledge_over_f (D.xp.reduced_ok κ) D.t0 (gen_th _ het) hσ D.la0 (fun s => s.2.2) id D.BF
      (fun st s => D.P0.ck st s.1 ()) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ h => h)
      (fun st w => Wit st (D.sym w)) hpin hD hZ
      (fun st ω y w => (front st ω y w).bind fun s hs => ?_) hQ hQ0)
  by_cases k : D.val s = D.tv s w
  · exact (iter_triv (le_trans (by positivity) h1) _ _ _).bind fun _ _ => .ret fun a c _ => hs a c k
  · exact ((D.rd h1 s w).sound _ k).bind fun o e => .ret fun _ _ z => e trivial z.symm

end FD

namespace FlatSoundness
open MaskedFront
variable {F0 F ι R J K Ω X Qs U W Row Z : Type} [Field F0] [Field F] [Fintype F] [Fintype ι] [DecidableEq ι]
  [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J] [Field K] [Algebra F K] [Fintype K]
  [Fintype Ω] [Fintype Qs] [Algebra F0 K] [Fintype U] [DecidableEq U] [AddCommGroup W] [Module K W]
  [Fintype Row] [DecidableEq Row] [Fintype Z] [DecidableEq Z] {b n lf l hc : ℕ}

variable {D : FD F0 F R J K Ω X (Out K Row Z (R × Fin b × Fin n) hc) Qs U b n lf} (Φ : Fmt D W l)
theorem walletSound_parts {q lh κ a D' D1 σ0 : ℕ} {εp εg εQ εm ε6 : ℚ} {pr : K →ₗ[F] F} {pt : Qs → Fin q → F}
    {r4 : R → Fin lh → Fin 4} {gd Bx}
    (hB : ∀ ω y0 s ζ y' c x i, Bx ω y0 s ζ y' c x (r4 i) = D.xp.Cv ω y0 s ζ y' c x (some i))
    (hpr : pr ≠ 0) (hr : Function.Injective r4)
    (hpos : ∀ Q u, u ∈ D.P0.pos Q ↔ ∃ t, pt Q t = u) (h1 : 1 / (Fintype.card K : ℚ) ≤ D.ε1)
    (h6 : 6 / (Fintype.card K : ℚ) ≤ ε6) (hm : q / (Fintype.card K : ℚ) ≤ εm) (het : Gen F D.et D1)
    (hσ : σ0 < D1)
    (hpin : ∀ (x : ι → F) v, SampledLists.PinOK (Fin 1 → F) D.P0.ξ D.P0.φ x v κ a D' σ0 εp εg) (hD : 2 ≤ D')
    (hZ : ∀ ζ ∈ D.P0.Zs, Gen F (th D.P0.T ζ) D')
    (hQ : ∀ A : Finset F, A.card < a → Pr (fun Q => D.P0.pos Q ⊆ A) ≤ εQ) (hQ0 : 0 ≤ εQ) :
    Holds id (D.xp.ytree ι pr pt r4 Bx gd κ a εp
      (((max D.P0.dh (D.P0.dB + κ / b) + σ0 : ℕ) : ℚ) / Fintype.card K) εg εQ εm ε6
      fun st good acc π => good → acc → Φ.Rel st (D.sym (Om D.P0.T D.P0.Xc D.t0 π))) := by
  refine D.walletSound hpr hr hpos h1 h6 hB hm het hσ Φ.Rel hpin hD hZ (fun st ω y w => ?_) hQ hQ0
  simp only [Φ.mid, Φ.vl, Φ.tv]
  exact (front_steps_sound _ (Φ.ok st) (Φ.wires st _) (Φ.chk st _)).1.mono fun s h a c => h a (Φ.ck _ _ c)
/-- completeness of the same tree on coins that V does not refuse -/
theorem walletComplete
    {q lh κ a : ℕ} {εp εζ εg εQ εm ε6 : ℚ} {pr : K →ₗ[F] F} {pt : Qs → Fin q → F}
    {r4 : R → Fin lh → Fin 4} {Bx} [Nonempty ι]
    (hB : ∀ ω y0 s ζ y' c x i, Bx ω y0 s ζ y' c x (r4 i) = D.xp.Cv ω y0 s ζ y' c x (some i))
    (ck : ∀ st s, s.ok → D.P0.ck st s ()) (hpr : pr ≠ 0) (hr : Function.Injective r4)
    (hpos : ∀ Q u, u ∈ D.P0.pos Q ↔ ∃ t, pt Q t = u) (h1 : 1 / (Fintype.card K : ℚ) ≤ D.ε1)
    (h6 : 6 / (Fintype.card K : ℚ) ≤ ε6) (hκ : 1 ≤ κ) (hξ : ∀ ω j, Gen F (D.P0.ξ ω j) 2)
    (hZ : ∀ ζ ∈ D.P0.Zs, Gen F ζ 2) (p : ι → F) (hp : ∀ Q, ∀ u ∈ D.P0.pos Q, ∃ i, p i = u) (st0 : X)
    (f : R → Fin b → F[X]) (hf : ∀ i, (asmX D.P0.T D.P0.Xc (f i)).natDegree ≤ κ)
    (hd : ∀ i c, D.P0.dB + (f i c).natDegree ≤ D.P0.dh)
    (hw : Φ.Rel st0 (D.sym fun i c => aeval D.t0 (f i c))) (h0 : (D.del fun i c => aeval D.t0 (f i c)) = 0) :
    Wins id (D.xp.ytree ι pr pt r4 Bx (fun s => s.1.ok) κ a εp εζ εg εQ εm ε6
      fun st good acc _ => good → st = st0 ∧ acc) := by
  refine D.xp.ytree_complete hpr hr hB hpos h6 (εζ := 0) st0 (XP.xtreeR_complete (D.xp.reduced_ok κ) hκ hξ
    (fun ζ h => gen_th _ (hZ ζ h)) p (fun Q _ => hp Q) st0 f hf (fun i => i.elim0) fun ω y =>
      (front_complete Φ st0 ω y _ hw h0).bind fun s hs => ?_)
  refine Wins.bind (P := fun o => s.ok → o.2 = D.la0 (∑ i, ∑ c, aeval D.t0 (D.BF (s, o.1, 0) i c) *
    aeval D.t0 (f i c))) ?_ fun o e => .ret ⟨∑ i, ∑ c, D.BF (s, o) i c * f i c,
    by simp [FD.xp, Polynomial.map_sum], natDegree_map_le.trans (natDegree_sum_le_of_forall_le _ _ fun i _ =>
      natDegree_sum_le_of_forall_le _ _ fun c _ => natDegree_mul_le.trans
        ((add_le_add (D.BF_deg _ i c) le_rfl).trans (hd i c))), fun k => ⟨ck _ _ k, Eq.trans ?_ (e k).symm⟩⟩
  · by_cases k : s.ok
    · rw [hs k]; exact (D.rd h1 s _).compl.mono fun o e _ => e trivial
    · exact (iter_triv' _ _ _).mono fun _ _ z => absurd z k
  · simp only [map_sum, map_mul]; rfl

end FlatSoundness
end SampledLists
#print axioms SampledLists.XP.xtreeR_complete
#print axioms SampledLists.FlatSoundness.walletSound_parts
#print axioms SampledLists.FlatSoundness.walletComplete
