import StatelessSigner.ForgeryBoundAssembly
import StatelessSigner.QuantumWeights
import StatelessSigner.VerifierDecisionTree
import StatelessSigner.VerifierCount
/-! The forgery bound with quantum queries, for the abstract signer and for the scheme. -/
open Finset BigOperators Classical Function
namespace HashSigs
open QuantumForgery
theorem RandomFunctionGame.rand_fn_bound_quantum_abs {t : RandomFunctionGame.Ty} [Fintype t.U] [Fintype t.Seed] [Fintype t.K] [Fintype t.P] [Fintype t.O]
    [Fintype t.M] [Fintype t.R] [Fintype t.Msg] [Fintype t.Ad] [Fintype t.Sec] [Fintype t.Val]
    [Fintype t.Out] [Nonempty t.Seed] [Nonempty t.K] [Nonempty t.P] [Nonempty t.R] [Nonempty t.Val]
    [Nonempty t.Out] : RandomFunctionGame.RandFnBoundQuantum t := by
  intro A mk G Ot p ψ q c Q δ hm ht hδ hG hψ hq hc
  exact RandomFunctionGame.assemble A mk p ψ Q q c δ hG hψ hq hc
    (small4 (RandomFunctionGame.fam1 A mk) (RandomFunctionGame.fam2 A mk) (RandomFunctionGame.fam3 A mk) (RandomFunctionGame.fam4 A mk) hG _ (RandomFunctionGame.wsum1 A mk) p ψ)
    (small4 (RandomFunctionGame.fam5 A mk hm ht) (RandomFunctionGame.fam6 A mk hm) (RandomFunctionGame.fam7 A mk δ ht hδ) (RandomFunctionGame.fam8 A mk) hG _
      (RandomFunctionGame.wsum2 A mk δ hm ht hδ) p ψ)
    (fun _ g _ _ h => RandomFunctionGame.ansL2 A mk g h) (fun _ _ h k => RandomFunctionGame.E1_false A mk hm h k)

namespace QuantumForgery
variable {Q A O X Y α : Type} {R : Reg Q A}
def Prog.bind : Prog R O → (O → Prog R O) → Prog R O
  | .done o, k => k o
  | .meas n K hK nx, k => .meas n K hK fun i => (nx i).bind k
  | .qry p, k => .qry (p.bind k)
  | .ask q nx, k => .ask q fun a => (nx a).bind k
theorem nq_bind {k : O → Prog R O} (hk : ∀ o q, nq (k o) q) (p : Prog R O) (q) (h : nq p q) : nq (p.bind k) q := by
  induction p generalizing q with
  | done o => exact hk _ _
  | meas n K hK nx ih => exact fun i => ih i _ (h i)
  | qry p ih => obtain ⟨q', e, h⟩ := h; exact ⟨q', e, ih _ h⟩
  | ask y nx ih => exact fun a => ih _ _ (h _)
theorem nc_bind {ev : Q → Prop} {k : O → Prog R O} {n : ℕ} (hk : ∀ o c, nc ev (k o) (c + n)) (p : Prog R O) (c)
    (h : nc ev p c) : nc ev (p.bind k) (c + n) := by
  induction p generalizing c with
  | done o => exact hk _ _
  | meas n K hK nx ih => exact fun i => ih i _ (h i)
  | qry p ih => exact ih _ h
  | ask y nx ih => obtain ⟨c', e, h⟩ := h; exact ⟨c' + n, by omega, fun a => ih _ _ (h _)⟩
theorem prob_bind {ans : Hs Q A → Q → A} {E E' : O → Hs Q A → Prop} {k : O → Prog R O}
    (hk : ∀ o θ ψ, E o θ → ‖ψ‖ ^ 2 ≤ prob ans E' (k o) θ ψ) (p : Prog R O) (θ ψ) :
    prob ans E p θ ψ ≤ prob ans E' (p.bind k) θ ψ := by
  induction p generalizing θ ψ with
  | done o =>
    by_cases h : E o θ
    · exact (prob_le _ _ _ _).trans (hk _ _ _ h)
    · exact le_trans (by simp [prob, tot, ind_neg h]) (prob_nonneg _ _ _ _)
  | meas n K hK nx ih => exact sum_le_sum (s := univ) fun i _ => ih i θ (K i ψ)
  | qry p ih => exact add_le_add le_rfl (ih _ _)
  | ask y nx ih => exact add_le_add le_rfl (ih _ _ _)
/-- Run a decision tree for at most n steps. -/
def tp (g : X → Q) (rd : A → Y) (o : O) : Tree X Y α → ℕ → Prog R O
  | .ask x k, n + 1 => .ask (g x) fun a => tp g rd o (k (rd a)) n
  | _, _ => .done o
variable (g : X → Q) (rd : A → Y) (o : O)
theorem nq_tp (t : Tree X Y α) (n q) : nq (tp (R := R) g rd o t n) q := by
  induction n generalizing t with
  | zero => cases t <;> trivial
  | succ n ih => cases t with
    | ret a => trivial
    | ask x k => exact fun a => ih _
theorem nc_tp {ev : Q → Prop} (h : ∀ x, ev (g x)) (t : Tree X Y α) (n c) :
    nc ev (tp (R := R) g rd o t n) (c + n) := by
  induction n generalizing t with
  | zero => cases t <;> trivial
  | succ n ih => cases t with
    | ret a => trivial
    | ask x k => exact ⟨c + n, by simp [h x, add_assoc], fun a => ih _⟩
theorem prob_tp (F : Q → A) (E : O → Hs Q A → Prop) (t : Tree X Y α) (n) (θ) (ψ : R.St)
    (h : (t.tr fun x => rd (F (g x))).length ≤ n)
    (hE : ∀ η, (∀ q, asked η q ↔ asked θ q ∨ ∃ x ∈ t.tr fun x => rd (F (g x)), g x = q) → E o η) :
    ‖ψ‖ ^ 2 ≤ prob (fun _ => F) E (tp g rd o t n) θ ψ := by
  induction t generalizing n θ with
  | ret a => simp [tp, prob, tot, ind_pos (hE θ (by simp [Tree.tr]))]
  | ask x k ih =>
    obtain _ | n := n
    · simp [Tree.tr] at h
    · have := ih (rd (F (g x))) n ((g x, F (g x)) :: θ) (by simpa [Tree.tr] using h) fun η k => hE η fun q => by
        rw [k, asked_cons]; simp only [Tree.tr, List.mem_cons, exists_eq_or_imp]; tauto
      simpa only [tp, prob, tot, Pi.zero_apply, zero_mul, zero_add] using this
end QuantumForgery

namespace Par
open RandomFunctionGame
variable {Γ Val Out Y : Type} (π : Par Γ Val Out Y) {U Seed K P O M R Msg : Type}
  [Inhabited Γ] [Inhabited Val] (mk : List Val → Msg)
local notation "t" => π.ty U Seed K P O M R Msg
variable [Finite Γ] [Fintype U] [Fintype Seed] [Fintype K] [Fintype P] [Fintype O] [Fintype M]
  [Fintype R] [Fintype Msg] [Fintype Val] [Fintype Out] [Fintype Y] [Nonempty Seed] [Nonempty K]
  [Nonempty P] [Nonempty R] [Nonempty Out]
noncomputable def rdO : Ans t × Option (P × R × π.Body) → Out
  | (.out o, _) => o
  | (.pub _ w, _) => (w.1 π.absF.top).getD (Classical.arbitrary _)
  | _ => Classical.arbitrary _
/-- The final verification, as a program. -/
noncomputable def checkQ (G : Reg (Qry t) (Ans t × Option (P × R × π.Body))) (x : U × M × P × R × π.Body) :
    Prog G (U × M × P × R × π.Body) :=
  .ask (.pub x.1) fun a => .ask (.ev8 (x.2.2.1, x.2.2.2.1, π.rdO a, x.2.1)) fun d =>
    tp (fun e => .evH (x.2.2.1, π.code e.1, mk e.2)) π.rdO x (π.cmp_trace x.2.2.2.2.raw (π.rdO d)).choose
      (π.nVf - 1)

/-- The forgery bound for the scheme. The adversary makes q quantum queries and c classical evaluations of its
own; the final Vf adds nVf. A run that signs more than Q pairs under one key loses. -/
theorem rand_fn_bound_quantum (hf : π.Fit mk) (G : Reg (Qry t) (Ans t × Option (P × R × π.Body)))
    (p : Prog G (U × M × P × R × π.Body)) (ψ : G.St) (q c Q : ℕ) (hG : ∀ x, (G.pt x).isEval = true)
    (hψ : ‖ψ‖ = 1) (hq : nq p q) (hc : nc (fun y => y.isEval = true) p c) :
    √(𝔼 w : World t, prob (fun _ => π.realC mk w) (fun x θ => π.Forge mk w θ x ∧ Within Q θ) p [] ψ) ≤
      2 * q * (√(eps1 U Seed K O R) + √(π.eps2 U Q)) +
        √((c + π.nVf : ℕ) * (eps1 U Seed K O R + π.eps2 U Q) + phi Out U Seed K P) := by
  refine le_trans (Real.sqrt_le_sqrt (expect_le_expect fun w _ => ?_))
    (π.linkQ mk rand_fn_bound_quantum_abs hf G (p.bind (π.checkQ mk G)) ψ q (c + π.nVf) Q hG hψ
      (nq_bind (k := π.checkQ mk G) (fun x q a d => nq_tp _ _ _ _ _ _) p q hq)
      (nc_bind (k := π.checkQ mk G) (fun x c => ⟨c + π.nVf, by simp [Qry.isEval], fun a =>
        ⟨c + (π.nVf - 1), by simp only [Qry.isEval, nVf, if_true]; omega, fun d => nc_tp _ _ _ (by intro _; rfl) _ _ _⟩⟩) p c hc))
  refine prob_bind ?_ _ _ _
  rintro ⟨u, m, p', r, b⟩ θ ψ ⟨⟨h1, h2, h3⟩, h4⟩
  have e1 : π.rdO (π.realC mk w (.pub u)) = π.vkW mk w u := by
    simp only [realC, real, rdO, Abs.view, if_neg (π.absF.top_pub _), Option.getD_some, vk_W]
  have sp := ((π.cmp_trace b.raw (π.H8W w p' r (π.vkW mk w u) m)).choose_spec
    fun e => w.H (p', π.code e.1, mk e.2)).1
  have := prob_tp (R := G) (fun e => Qry.evH (p', π.code e.1, mk e.2)) π.rdO (u, m, p', r, b) (π.realC mk w)
    (fun x θ => π.Forge mk w θ x ∧ π.Checked mk w θ x ∧ Within Q θ)
    (π.cmp_trace b.raw (π.H8W w p' r (π.vkW mk w u) m)).choose (π.nVf - 1)
    ((.ev8 (p', r, π.vkW mk w u, m), π.realC mk w (.ev8 (p', r, π.vkW mk w u, m))) ::
      (.pub u, π.realC mk w (.pub u)) :: θ) ψ
    (((congrArg List.length sp).trans (trace_length h1)).le.trans (by unfold nVf; omega)) ?_
  · simp only [checkQ, prob, tot, Pi.zero_apply, zero_mul, zero_add, e1] at this ⊢
    exact this
  · intro η k
    have k' : ∀ q : Qry t, q.isEval = false → q ≠ .pub u → (asked η q ↔ asked θ q) := by
      intro q a b
      rw [k, asked_cons, asked_cons]
      constructor
      · rintro ((rfl | rfl | h) | ⟨x, _, rfl⟩)
        · simp [Qry.isEval] at a
        · exact absurd rfl b
        · exact h
        · simp [Qry.isEval] at a
      · exact fun h => .inl (.inr (.inr h))
    refine ⟨⟨h1, fun h => h2 ((k' _ rfl (by simp)).1 h), fun o h => h3 o ((k' _ rfl (by simp)).1 h)⟩,
      ⟨(k _).2 (.inl ((asked_cons _ _ _).2 (.inl rfl))), fun e he => (k _).2 (.inr ⟨e, ?_, rfl⟩)⟩, fun u' => ?_⟩
    · exact (congrArg (e ∈ ·) sp).mpr he
    · have := h4 u'
      simpa only [fun o m => k' (.sign u' o m) rfl (by simp)] using this
end Par
end HashSigs
