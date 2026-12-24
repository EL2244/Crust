import HashSignerSecurity.ForgeryProofFrame
import StatelessSigner.QuantumOracleShape
import StatelessSigner.RandomFunctionLink
/-! The forgery bound with quantum queries: statements, and the step from the abstract signer to the scheme. -/
open Finset BigOperators Classical
namespace HashSigs
open QuantumForgery
theorem Fam.bound {Ω Q A O : Type} [Fintype Ω] {R : Reg Q A} {ans : Ω → Hs Q A → Q → A} {ev : Q → Prop}
    {S : Ω → Hs Q A → Q → Prop} {wt : Ω → Q → ℝ} (F : Fam ans ev S wt) (hR : ∀ x, ev (R.pt x))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p : Prog R O) (ψ : R.St) :
    𝔼 ω, chg a b (ans ω) (fun θ q => ind (S ω θ q)) p ψ ≤ 𝔼 ω, chg a b (ans ω) (fun _ q => wt ω q) p ψ := by
  letI := F.fW; letI := F.nW; letI := F.fι
  exact (expect_le_expect fun ω _ => chg_mono ha hb _ _ fun θ q => ind_mono (F.hS ω θ q)).trans
    (QuantumForgery.hidden ha hb p ψ ans F.l F.hid F.tgt wt F.ha F.hb (fun ω x a θ i => F.he ω _ a θ i (hR x)) F.hc F.hd F.hw)

theorem small4 {Ω Q A O : Type} [Fintype Ω] {R : Reg Q A} {ans : Ω → Hs Q A → Q → A} {ev : Q → Prop}
    {S1 S2 S3 S4 : Ω → Hs Q A → Q → Prop} {w1 w2 w3 w4 : Ω → Q → ℝ} (F1 : Fam ans ev S1 w1)
    (F2 : Fam ans ev S2 w2) (F3 : Fam ans ev S3 w3) (F4 : Fam ans ev S4 w4) (hR : ∀ x, ev (R.pt x)) (ε : Ω → ℝ)
    (h : ∀ ω q, w1 ω q + (w2 ω q + (w3 ω q + w4 ω q)) ≤ if ev q then ε ω else 0) (p : Prog R O) (ψ : R.St) :
    Small ev ans (fun ω θ q => S1 ω θ q ∨ S2 ω θ q ∨ S3 ω θ q ∨ S4 ω θ q) ε p ψ := fun a b ha hb =>
  (chg_or ha hb ans _ _ _ _ p ψ (F1.bound hR ha hb p ψ) (chg_or ha hb ans _ _ _ _ p ψ (F2.bound hR ha hb p ψ)
    (chg_or ha hb ans _ _ _ _ p ψ (F3.bound hR ha hb p ψ) (F4.bound hR ha hb p ψ)))).trans
    (expect_le_expect fun ω _ => chg_mono ha hb _ _ fun _ q => h ω q)

namespace RandomFunctionGame
theorem clean_Clean {t : Ty} {S : Hist t → Qry t → Prop} {θ : Hist t} (h : clean S θ) : Clean S θ := by
  induction θ with
  | nil => intro η q a k; simp at k
  | cons e θ ih =>
    intro η q a k
    rcases List.suffix_cons_iff.1 k with k | k
    · injection k with k1 k2; subst k1 k2; exact h.1
    · exact ih h.2 _ _ _ k
/-- At most Q signed pairs a key. -/
def Within {t : Ty} {α : Type} (Q : ℕ) (θ : List (Qry t × α)) : Prop :=
  ∀ u, Set.ncard {x : t.O × t.M | asked θ (.sign u x.1 x.2)} ≤ Q

/-- The forgery bound for the abstract signer: q quantum queries, c classical evaluations. -/
def RandFnBoundQuantum (t : Ty) [Fintype t.U] [Fintype t.Seed] [Fintype t.K] [Fintype t.P] [Fintype t.O]
    [Fintype t.M] [Fintype t.R] [Fintype t.Msg] [Fintype t.Ad] [Fintype t.Sec] [Fintype t.Val]
    [Fintype t.Out] [Nonempty t.Seed] [Nonempty t.K] [Nonempty t.P] [Nonempty t.R] [Nonempty t.Val]
    [Nonempty t.Out] : Prop :=
  ∀ (A : Abs t.Ad t.Sec t.Val t.Out) (mk : List t.Val → t.Msg) (G : Reg (Qry t) (Ans t)) (Ot : Type)
    (p : Prog G Ot) (ψ : G.St) (q c Q : ℕ) (δ : ℝ), MkInj A mk →
    (∀ x, pr (fun o => A.tr o = x) ≤ 1 / crd t.Val) →
    (∀ V T, T ≠ A.top → pr (A.hit V T) ≤ max (1 / crd t.Val) δ) →
    (∀ x, (G.pt x).isEval = true) → ‖ψ‖ = 1 → nq p q → nc (fun y => y.isEval = true) p c →
    √(𝔼 w : World t, prob (fun _ => real A mk w) (fun _ θ => Win A mk w θ ∧ Within Q θ) p [] ψ) ≤
      2 * q * (√(eps1 t) + √(𝔼 L : t.U → Fin Q → t.Out, eps2 A δ L)) +
      √(c * (eps1 t + 𝔼 L : t.U → Fin Q → t.Out, eps2 A δ L) +
        crd t.U ^ 2 / 2 * (1 / crd t.Seed + 2 / crd t.K + 1 / crd t.P + 1 / crd t.Out))
end RandomFunctionGame

theorem asked_fst {Q A B : Type} {θ : List (Q × A)} {η : List (Q × B)}
    (h : θ.map Prod.fst = η.map fun e => id e.1) : asked θ = asked η := by
  funext q
  have := congrArg (q ∈ ·) h
  simpa [asked] using this

theorem ex_le' {Ω : Type} {i j : Fintype Ω} {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    (@univ Ω i).expect f ≤ (@univ Ω j).expect g := by
  obtain rfl := Subsingleton.elim i j; exact expect_le_expect fun ω _ => h ω

namespace Par
open RandomFunctionGame
variable {Γ Val Out Y : Type} (π : Par Γ Val Out Y) {U Seed K P O M R Msg : Type}
  [Inhabited Γ] [Inhabited Val] (mk : List Val → Msg)
local notation "t" => π.ty U Seed K P O M R Msg
variable [Finite Γ] [Fintype U] [Fintype Seed] [Fintype K] [Fintype P] [Fintype O] [Fintype M]
  [Fintype R] [Fintype Msg] [Fintype Val] [Fintype Out] [Fintype Y] [Nonempty Seed] [Nonempty K]
  [Nonempty P] [Nonempty R] [Nonempty Out]
theorem linkQ (hB : RandFnBoundQuantum t) (hf : π.Fit mk) (G : Reg (Qry t) (Ans t × Option (P × R × π.Body)))
    (p : Prog G (U × M × P × R × π.Body)) (ψ : G.St) (q c Q : ℕ) (hG : ∀ x, (G.pt x).isEval = true)
    (hψ : ‖ψ‖ = 1) (hq : nq p q) (hc : nc (fun y => y.isEval = true) p c) :
    √(𝔼 w : World t, prob (fun _ => π.realC mk w)
        (fun x θ => π.Forge mk w θ x ∧ π.Checked mk w θ x ∧ Within Q θ) p [] ψ) ≤
      2 * q * (√(eps1 U Seed K O R) + √(π.eps2 U Q)) +
        √(c * (eps1 U Seed K O R + π.eps2 U Q) + phi Out U Seed K P) := by
  let φ : Qry t → Ans t → Ans t × Option (P × R × π.Body) := fun _ a => (a, π.asm a)
  have len : ∀ T : π.AdF, (π.absF.kids T).length = (π.kids T.1).length := fun T =>
    ((congrArg List.length (π.kidsF_val T)).symm.trans (List.length_map _)).symm
  have := hB π.absF mk (G.map id φ) _ (p.map id φ []) ψ q c Q (1 / crd Y)
    (fun T x y a b => hf.mk_inj T.1 x y T.2 (len T ▸ a) (len T ▸ b)) hf.tr_bal
    (fun V T _ => π.hit_le mk hf _ _) hG hψ (nq_map _ _ _ _ _ hq) (nc_map _ _ _ _ _ _ hc)
  simp only [RandomFunctionGame.eps2, cov_eq] at this
  refine le_trans (Real.sqrt_le_sqrt (ex_le' fun w => ?_)) this
  rw [show π.realC mk w = fun q => φ q (real π.absF mk w (id q)) from funext (π.realC_eq mk w),
    prob_map id φ (real π.absF mk w) _ p [] [] ψ rfl]
  refine prob_mono ?_ _ _ _
  rintro ⟨x, η⟩ θ ⟨⟨a, b, c⟩, e⟩
  have := π.win_of_forge mk a b
  simp only [Win, Within, asked_fst e] at this c ⊢
  exact ⟨this, c⟩
end Par
end HashSigs
