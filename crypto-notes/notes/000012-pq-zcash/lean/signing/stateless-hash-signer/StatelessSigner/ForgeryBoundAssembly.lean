import StatelessSigner.QuantumBoundStatement
import StatelessSigner.QuantumPhiAnswers
/-! Assembly of the forgery bound. -/
open Finset BigOperators Classical Function
namespace HashSigs.RandomFunctionGame
open QuantumForgery
variable {t : Ty} [Fintype t.U] [Fintype t.Seed] [Fintype t.K] [Fintype t.P] [Fintype t.O]
    [Fintype t.M] [Fintype t.R] [Fintype t.Msg] [Fintype t.Ad] [Fintype t.Sec] [Fintype t.Val]
    [Fintype t.Out] [Nonempty t.Seed] [Nonempty t.K] [Nonempty t.P] [Nonempty t.R] [Nonempty t.Val]
    [Nonempty t.Out] (A : Abs t.Ad t.Sec t.Val t.Out) (mk : List t.Val → t.Msg)
    {G : Reg (Qry t) (Ans t)} {Ot : Type} (p : Prog G Ot) (ψ : G.St) (Q : ℕ)
def E0 (ω : Oq t Q) (θ : Hist t) : Prop := Good A ω.1 ∧ Win A mk (psi0 A mk ω).1.world θ ∧ InQ Q θ

theorem world0 (hψ : ‖ψ‖ = 1) :
    𝔼 w : World t, prob (fun _ => real A mk w) (fun _ θ => Win A mk w θ ∧ Within Q θ) p [] ψ ≤
      (𝔼 ω : Oq t Q, prob (ans0 A mk ω) (fun _ => E0 A mk Q ω) p [] ψ) +
        crd t.U ^ 2 / 2 * (1 / crd t.Seed + 2 / crd t.K + 1 / crd t.P + 1 / crd t.Out) := by
  rw [← ((lW (t := t) (Q := Q)).fst (Ex t)).expect_get]
  refine (ex_inj _ (fun ω => (prob_le _ _ _ _).trans (by simp [hψ])) (fun ω : Oq t Q => Good A ω.1)
    (psi0 A mk) fun _ _ => psi0_inj A mk).trans (add_le_add (expect_le_expect fun ω _ => ?_) ?_)
  · split_ifs with g
    · rw [show ans0 A mk ω = fun _ => real A mk (psi0 A mk ω).1.world from
        funext fun θ => funext fun q => (psi0_real A mk g θ q).symm]
      exact prob_mono (fun _ _ h => ⟨g, h⟩) _ _ _
    · exact prob_nonneg _ _ _ _
  · refine le_trans (le_of_eq ?_) (partGood (Q := Q) A)
    unfold pr; rw [ex_prod]; exact expect_congr rfl fun i _ => by by_cases g : Good A i <;> simp [g]

theorem law (hG : ∀ x, (G.pt x).isEval = true) :
    𝔼 ω : Oq t Q, prob (ans1 A mk ω) (fun _ θ => E0 A mk Q ω θ ∧ clean (S1 ω) θ) p [] ψ ≤
      𝔼 ω : Oq t Q, prob (ansL A mk (theta A ω)) (fun _ => E1 A mk (theta A ω).1) p [] ψ := by
  rw [← ex_bij (theta A) (theta_inv A).injective
    (fun ω : Oq t Q => prob (ansL A mk ω) (fun _ => E1 A mk ω.1) p [] ψ)]
  exact relabel _ _ _ _ phi phi_inj
    (fun f ω _ h => (phi_E1 A mk ω f f).1 (win_E1 A mk h.1.1 h.1.2.1 h.1.2.2 (clean_Clean h.2)))
    (fun f ω θ x s => phi_ans_ev A mk ω s (hG x)) (fun f ω θ q a s => phi_ans_ask A mk ω s) p ψ

theorem assemble (q c : ℕ) (δ : ℝ) (hG : ∀ x, (G.pt x).isEval = true) (hψ : ‖ψ‖ = 1) (hq : nq p q)
    (hc : nc (fun y => y.isEval = true) p c)
    (s1 : Small (fun y => y.isEval = true) (ans1 A mk) (S1 (Q := Q)) (fun _ => eps1 t) p ψ)
    (s2 : Small (fun y => y.isEval = true) (ans2 A mk) (S2 (Q := Q) A mk) (fun ω => eps2 A δ ω.1.L) p ψ)
    (h2 : ∀ ω : Oq t Q, Good A ω.1 → ∀ θ q, ¬ S2 A mk ω θ q → ansL A mk (theta A ω) θ q = ans2 A mk ω θ q)
    (fin : ∀ (ω : Oq t Q) θ, E1 A mk (theta A ω).1 θ → ¬ Clean (S2 A mk ω) θ) :
    √(𝔼 w : World t, prob (fun _ => real A mk w) (fun _ θ => Win A mk w θ ∧ Within Q θ) p [] ψ) ≤
      2 * q * (√(eps1 t) + √(𝔼 L : t.U → Fin Q → t.Out, eps2 A δ L)) +
      √(c * (eps1 t + 𝔼 L : t.U → Fin Q → t.Out, eps2 A δ L) +
        crd t.U ^ 2 / 2 * (1 / crd t.Seed + 2 / crd t.K + 1 / crd t.P + 1 / crd t.Out)) := by
  have := two_hops (fun y => y.isEval = true) (ans0 A mk) (ans1 A mk) (fun ω => ansL A mk (theta A ω))
    (ans2 A mk) S1 (S2 A mk) (fun ω : Oq t Q => Good A ω.1) (fun ω => Good A ω.1)
    (fun ω _ => E0 A mk Q ω) (fun ω _ => E1 A mk (theta A ω).1) p ψ hψ q c hq hc _ _
    (fun _ => le_trans (by positivity) (le_max_left _ _))
    (fun _ => le_trans (by positivity) ((le_max_left _ _).trans (le_max_left _ _))) _ _ (by positivity)
    (world0 A mk p ψ Q hψ) (fun _ _ _ h => h.1) (fun _ g _ _ h => ans01 A mk g h) s1 (law A mk p ψ Q hG)
    (fun _ _ _ h => h.1) h2 s2 (fun ω _ θ h k => fin ω θ h (clean_Clean k))
  rw [Fintype.expect_const] at this
  rw [← ((lL (t := t) (Q := Q)).fst (Ex t)).expect_get]
  exact this
end HashSigs.RandomFunctionGame
