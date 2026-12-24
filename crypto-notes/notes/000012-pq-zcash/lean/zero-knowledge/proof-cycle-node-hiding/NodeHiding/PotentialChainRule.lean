import NodeHiding.ProofDraws
import Reproof.AttemptDraws
import Reproof.UniversalKeys
import Reproof.DrawReplacement
open Finset Classical
noncomputable section
namespace NodeHiding
open Reproofs Law
section
variable {X W Ω Msg C J K Z : Type} [Field K] {a e : ℕ} (I : IOP X W Ω Msg C J (Fin a → K))
    (h : Hsh X Msg C J K Z a e)

def comp [Finite K] (κ : Fin (a + e - 1) → K) : Compiler X Msg C J (Fin a → K) (Fin e → K) Z Unit :=
  ⟨fun _ _ => True, fun _ t p => h.H t p.2 p.1,
    fun x _ _ m d _ => h.Γ x κ (fun t => (d t).getD (h.H t 0 0)) m, fun _ _ => none, ret 0, ret 0, unif _, 1⟩

def conv (κ : Fin (a + e - 1) → K) (r : Rec Msg C J (Fin a → K) (Fin e → K) Z) : PRec Msg C J K Z a e :=
  (κ, fun t => (r.2.2.1 t).getD (h.H t 0 0), (r.2.2.2.getD (([], []), fun _ => none)).1,
    (r.2.2.2.getD (([], []), fun _ => none)).2)

theorem exec_run [Finite K] (h0 : ∀ j, I.rnd j = 0) (x w κ r) (s : J → Fin e → K) (k : ℕ → Fin a → K)
    (hk : ∀ i, k i = 0) (i : ℕ) :
    let dg := fun t => h.H t (s t) (I.leaf x w r [] t + hankel κ (s t))
    let st := exec I (comp h κ) x w (hankel κ) r k s i
    (st.m, st.c) = run (I.msg x w r) (h.Γ x κ dg) i ∧ (0 < i → st.cell = fun t => some (dg t, s t)) := by
  intro dg
  induction i with
  | zero => exact ⟨rfl, fun h => absurd h (lt_irrefl _)⟩
  | succ i ih =>
    obtain ⟨e1, e2⟩ := ih
    have c : (exec I (comp h κ) x w (hankel κ) r k s (i + 1)).cell = fun t => some (dg t, s t) := by
      funext t
      cases i with
      | zero => simp [exec, h0, hk, comp, dg]
      | succ i =>
        have := congrFun (e2 (Nat.succ_pos _)) t
        rw [exec]; simp only [h0]; rw [if_neg (by omega)]; exact this
    refine ⟨?_, fun _ => c⟩
    have c' := c
    rw [exec] at c'
    simp only at c'
    simp only [run, ← e1]
    rw [exec]
    simp only [c']
    rfl

variable [Finite K] [Fintype J] [Finite Ω] [Nonempty Ω] [Finite Z]
theorem prec_eq (hI : Hid' I) (x w) : (unif (Dr Ω J K a e)).map (prec I h x w)
    = (unif _).bind fun κ => (attemptT I (comp h κ) (hankel κ) x w).map (conv h κ) := by
  refine ext_E fun f => ?_
  simp only [attemptT, attemptS, bind_eq, pure_eq, E_bind, E_map, E_ret, E_unif_prod, hI.coins]
  rw [E_comm]
  refine E_congr _ fun κ => E_congr _ fun r => ?_
  have : (comp h κ).shift = ret 0 := rfl
  have e2 : (comp h κ).salt = unif _ := rfl
  rw [this, e2, pi_ret, pi_unif, E_ret]
  refine E_congr _ fun s => congrArg f ?_
  obtain ⟨a1, a2⟩ := exec_run I h hI.rnd x w κ r s (fun i => if h : i < I.n then (0 : Fin a → K) else 0)
    (fun i => by simp) I.n
  have a3 := a2 hI.pos
  have g : ∀ v, (comp h κ).Good x v := fun _ => trivial
  simp only [prec, conv, record, g, if_true, Option.getD_some, a3, ← a1]
  rfl

theorem prec_law (hI : Hid' I) : ∃ D : X → Law (PRec Msg C J K Z a e), ∀ x w, I.R x w →
    DV ((unif (Dr Ω J K a e)).map (prec I h x w)) (D x)
      (Nat.card J * (Nat.card Z / (Nat.card K : ℝ) ^ e)) := by
  have := Fintype.ofFinite (Fin a → K)
  refine ⟨fun x => if c : ∃ w, I.R x w then (unif _).bind fun κ =>
    (idealT I (comp h κ) (hankel κ) x c.choose).map (conv h κ)
    else ret (0, fun t => h.H t 0 0, ([], []), fun _ => none), fun x w hw => ?_⟩
  have c : ∃ w, I.R x w := ⟨w, hw⟩
  simp only [c, dite_true, fun κ => (ideal_free I (comp h κ) hI.pwi hw c.choose_spec (hankel κ)).symm]
  rw [prec_eq I h hI]
  refine (DV.bindR _ fun κ _ => (attempt_dv I (comp h κ)
    (unifLeaf_first I _ hI.rnd fun x w j r => by convert hI.leaf x w j r) hw (hankel κ)).map _).mono ?_
  have := sum_del (hankel_univ (F := K) (a := a) (e := e)) (unif (Fin e → K))
    (fun t (p : (Fin a → K) × (Fin e → K)) => h.H t p.2 p.1) (m := (Nat.card (Fin e → K) : ℝ)⁻¹) fun s => by simp
  rw [E_map] at this
  refine this.trans (le_of_eq ?_)
  simp [Nat.card_pi, div_eq_mul_inv]
end

theorem retry_le {ρ P : Type} (att : Law ρ) (res : ρ → Option P) (cap : ℕ) :
    ∀ o, (retry att res cap).w o ≠ 0 → o.1.length ≤ cap := by
  induction cap with
  | zero => intro o h; rw [← supp_ret h]; simp
  | succ cap ih =>
    intro o h
    obtain ⟨rc, h1, h2⟩ := supp_bind h
    by_cases c : res rc = none
    · simp only [c, ite_true] at h2
      obtain ⟨o', h3, rfl⟩ := supp_map h2
      simpa using ih o' h3
    · simp only [c, ite_false] at h2
      rw [← supp_ret h2]; simp

/-- chain rule with a potential φ on the hidden state -/
theorem playS_dv {Req Ans σ : Type} (A : Adversary Req Ans) {O O' : σ → Req → Law (Ans × σ)} (φ : σ → ℝ)
    (h0 : ∀ s, 0 ≤ φ s) (h : ∀ s q, DV (O s q) (O' s q) (φ s - (O s q).E fun a => φ a.2)) (N : ℕ) :
    ∀ s hist, DV (playS A O N s hist) (playS A O' N s hist) (φ s) := by
  induction N with
  | zero => intro s hist; exact (DV.refl _).mono (h0 s)
  | succ N ih =>
    intro s hist
    simp only [playS]
    refine (DV.bindR _ (e := fun _ => φ s) fun o _ => ?_).mono (by simp)
    cases o with
    | none => simp only [Option.elim_none]; exact (DV.refl _).mono (h0 s)
    | some rq =>
      simp only [Option.elim_some]
      exact ((h s rq).bind (e := fun a => φ a.2) fun a _ => ih _ _).mono (by simp)

theorem retry_pot {ρ P : Type} {att att' : Law ρ} {ε : ℝ} (h : DV att att' ε) (res : ρ → Option P) (cap s : ℕ) :
    DV (retry att res (min cap s)) (retry att' res (min cap s))
      (s * ε - (retry att res (min cap s)).E fun o => ((s - o.1.length : ℕ) : ℝ) * ε) := by
  refine (retry_dv h res _).mono (le_of_eq ?_)
  rw [← E_mul', ← E_const (retry att res (min cap s)) (s * ε), ← E_sub]
  refine E_congr' _ fun o ho => ?_
  rw [Nat.cast_sub ((retry_le _ _ _ o ho).trans (min_le_right _ _))]; ring

theorem stepG_dv {Req Rc Ob : Type} (A : Adversary Req (List Rc × Option Ob)) {att att' : Req → Law Rc}
    {ε : ℝ} (h0 : 0 ≤ ε) (h : ∀ q, DV (att q) (att' q) ε) (res : Req → Rc → Option Ob) (cap N Q : ℕ) :
    DV (stepG A att res cap N Q) (stepG A att' res cap N Q) (Q * ε) :=
  (playS_dv A (fun s : ℕ => s * ε) (fun s => by positivity)
    (fun s q => by simpa only [E_map] using (retry_pot (h q) (res q) cap s).map _) N Q []).map _

section
variable {St In D₁ D₂ Pt Rc Ob : Type} [Finite D₁] [Nonempty D₁] [Finite D₂] [Nonempty D₂]
  {T : Two St In D₁ D₂ Pt Rc Ob} {L₁ L₂} {δ₁ δ₂ : ℝ}
theorem Two.Ok.one (h : T.Ok L₁ L₂ δ₁ δ₂) {st i} (v : T.Valid st i) :
    DV (T.one st i) ((L₁ st).bind (L₂ st)) (δ₁ + δ₂) :=
  ((h.point st i v).dv.chain (e := fun _ => δ₂) fun d _ => (h.proof st i d v).dv).mono (by simp)
end

theorem sqrt_lt_pow {a : ℝ} (k : ℕ) {t : ℝ} (ht : t = -(k / 10)) (h0 : 0 ≤ a) (h : a ^ 5 < (2 ^ k)⁻¹) : √a < 2 ^ t := by
  refine lt_of_pow_lt_pow_left₀ 10 (by positivity) ?_
  rw [← Real.rpow_natCast (2 ^ t), ← Real.rpow_mul (by norm_num), ht,
    show (-(k / 10 : ℝ)) * (10 : ℕ) = -(k : ℝ) by push_cast; ring, Real.rpow_neg (by norm_num), Real.rpow_natCast,
    show 10 = 2 * 5 by rfl, pow_mul, Real.sq_sqrt h0]
  exact h
end NodeHiding
