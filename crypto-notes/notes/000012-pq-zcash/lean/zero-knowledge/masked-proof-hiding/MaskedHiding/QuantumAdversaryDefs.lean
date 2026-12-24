import MaskedHiding.AdversaryGame
/-! Quantum adversaries in finite dimension.
The classical history is the path in a tree; the quantum state is an unnormalised vector on the basis B. -/
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law

abbrev Vec (B : Type) := EuclideanSpace ℂ B

/-- a round of at most s parallel queries: for each table a permutation of the basis that, at b, reads
the table at the points pts b only (such as |x, y⟩ ↦ |x, y + h x⟩ on s registers) -/
structure Qry (B Pt Val : Type) where
  s : ℕ
  pts : B → List Pt
  act : (Pt → Val) → B ≃ B
  len : ∀ b, (pts b).length ≤ s
  loc : ∀ h h' b, (∀ x ∈ pts b, h x = h' x) → act h b = act h' b

def Qry.U {B Pt Val : Type} [Fintype B] (Q : Qry B Pt Val) (h : Pt → Val) : Vec B ≃ₗᵢ[ℂ] Vec B :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Q.act h)

inductive QAdv (B Pt Val Rq Rc Out : Type) [Fintype B] : Type
  | done (o : Out) : QAdv B Pt Val Rq Rc Out
  | call (x : Pt) (k : Val → QAdv B Pt Val Rq Rc Out) : QAdv B Pt Val Rq Rc Out
  | req (q : Rq) (k : Rc → QAdv B Pt Val Rq Rc Out) : QAdv B Pt Val Rq Rc Out
  | query (Q : Qry B Pt Val) (k : QAdv B Pt Val Rq Rc Out) : QAdv B Pt Val Rq Rc Out
  /-- an instrument with Kraus operators M (n = 1: a unitary) -/
  | meas (n : ℕ) (M : Fin n → Vec B →ₗ[ℂ] Vec B) (hM : ∀ v, ∑ i, ‖M i v‖ ^ 2 = ‖v‖ ^ 2)
      (k : Fin n → QAdv B Pt Val Rq Rc Out) : QAdv B Pt Val Rq Rc Out

namespace QAdv
variable {B Pt Val Rq Rc Out σ : Type} [Fintype B]

/-- expectation of f (output, last state).  Calls and queries read rd of the state, which then ticks
(none: a call; some s: a round of s queries); requests are answered by O. -/
def val (rd : σ → Pt → Val) (tick : σ → Option ℕ → σ) (O : σ → Rq → Law (Rc × σ)) (f : Out → σ → ℝ) :
    QAdv B Pt Val Rq Rc Out → σ → Vec B → ℝ
  | done o, s, ψ => ‖ψ‖ ^ 2 * f o s
  | call x k, s, ψ => val rd tick O f (k (rd s x)) (tick s none) ψ
  | req q k, s, ψ => (O s q).E fun a => val rd tick O f (k a.1) a.2 ψ
  | query Q k, s, ψ => val rd tick O f k (tick s (some Q.s)) (Q.U (rd s) ψ)
  | meas _ M _ k, s, ψ => ∑ i, val rd tick O f (k i) s (M i ψ)

/-- chance of output 1 on fixed tables h (calls, queries) and a (requests); nx updates the state -/
def pr (h : σ → Pt → Val) (a : σ → Rq → Rc) (tick : σ → Option ℕ → σ) (nx : σ → Rq → Rc → σ)
    (A : QAdv B Pt Val Rq Rc Bool) (s : σ) (ψ : Vec B) : ℝ :=
  A.val h tick (fun s q => ret (a s q, nx s q (a s q))) (fun o _ => if o = true then 1 else 0) s ψ

/-- budgets on every branch: d rounds, T queries, C calls, N requests, counted at live states -/
def Bud (live : σ → Prop) (tick : σ → Option ℕ → σ) (nx : σ → Rq → Rc → σ) :
    QAdv B Pt Val Rq Rc Out → σ → ℕ → ℕ → ℕ → ℕ → Prop
  | done _, _, _, _, _, _ => True
  | call _ k, s, d, T, C, N => ∃ C', (if live s then C' + 1 else C') ≤ C ∧
      ∀ y, Bud live tick nx (k y) (tick s none) d T C' N
  | req q k, s, d, T, C, N => ∃ N', (if live s then N' + 1 else N') ≤ N ∧
      ∀ r, Bud live tick nx (k r) (nx s q r) d T C N'
  | query Q k, s, d, T, C, N => ∃ d' T', (if live s then d' + 1 else d') ≤ d ∧
      (if live s then T' + Q.s else T') ≤ T ∧ Bud live tick nx k (tick s (some Q.s)) d' T' C N
  | meas _ _ _ k, s, d, T, C, N => ∀ i, Bud live tick nx (k i) s d T C N
end QAdv

/-- "Given all that fixes the state before the step": R s ω ω' says that ω, ω' agree on it.  It is kept
backwards along steps and makes the first run's tables of earlier steps equal. -/
structure Filt {Ω Pt Val Rq Rc σ : Type} (R : σ → Ω → Ω → Prop) (h : Ω → σ → Pt → Val)
    (a : Ω → σ → Rq → Rc) (tick : σ → Option ℕ → σ) (nx : σ → Rq → Rc → σ) : Prop where
  tick : ∀ s e ω ω', R (tick s e) ω ω' → R s ω ω' ∧ h ω s = h ω' s
  nx : ∀ s q r ω ω', R (nx s q r) ω ω' → R s ω ω' ∧ a ω s q = a ω' s q

/-- the event p has chance at most P given the class of ω under R -/
def CondLe {Ω : Type} (μ : Law Ω) (R : Ω → Ω → Prop) (p : Ω → Prop) (P : ℝ) : Prop :=
  ∀ φ : Ω → ℝ, (∀ ω, 0 ≤ φ ω) → (∀ ω ω', R ω ω' → φ ω = φ ω') →
    (μ.E fun ω => if p ω then φ ω else 0) ≤ P * μ.E φ
end MaskedHiding
