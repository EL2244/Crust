import Vrf.Transparency.Statement.Hidden
import Vrf.Transparency.Statement.Many
/-! # Theorem 4 with one step for all hidden entries -/
noncomputable section
namespace Vrf.Transparency.Anchored
open Classical Common Vrf.Nizk Vrf.Core Alternating
variable {X Key S F Sh C Sd Z P K α : Type} [Field F] [AddCommGroup Sh] {V : Z → Type} {N : ℕ} (c : Cipher Key F Sh)

/-- Each hidden entry whose points nobody has asked for takes the next four pairs of `ws`, and its points are set for all later
calls. The state holds the pairs that are left, the places whose points were asked for, and the points that were set. -/
def plantedAll (ws : List (Fin 4 → F × F)) (T : Server X Key S F Sh C P Sd V N α) : Below X Key S F Sh C P Sd V N α :=
  let pts (s : Pk S F × F → Option (Fin 4 → F)) (p : Pk S F) (y : F) : Below X Key S F Sh C P Sd V N (Fin 4 → F) :=
    (s (p, y)).elim (points p y) pure
  Prod.fst <$> T.serve (fun
    | .inl (.pass (.inl (.inl (.inr (.inl z))))), s => (·, s.1, z :: s.2.1, s.2.2) <$> pts s.2.2 z.1 z.2
    | .inl q, s => (·, s) <$> call q
    | .inr (j, late, hid, p, y), s =>
      match (if late ∧ hid ∧ (p, y) ∉ s.2.1 then s.1 else []) with
      | w :: ws => (fun h₀ => ((c.cut 0, Fin.cons h₀ fun k => (w k).1, fun k => (w k).2), ws, (p, y) :: s.2.1,
          fun z => if z = (p, y) then some fun k => (w k).1 else s.2.2 z)) <$> firstPoint p y
      | [] => do (·, s.1, (p, y) :: s.2.1, s.2.2) <$> sealAt c j late p y (← pts s.2.2 p y))
    (ws, ([] : List (Pk S F × F)), fun _ : Pk S F × F => (none : Option (Fin 4 → F)))
variable [Fintype F] [Fintype Key] [Nonempty Key] [Fintype S] [Nonempty S] (Γ : System (c.rel (S := S)) V P K)
/-- The distinguisher against many keys. It makes `m` calls for four pairs, and runs the server once. -/
def sealerAll (m : ℕ) (T : Server X Key S F Sh C P Sd V N Prop) :
    Prog (All X S F C P Sd Z ⊕ Unit) (Two (All.Ans X S F C P Sd V) fun _ => Fin 4 → F × F) Prop := do
  let ws ← (List.replicate m ()).mapM fun _ => call (Sum.inr ())
  left ((labelling c.E).allIdeal Γ (plantedAll c ws T))
/-- **Theorem 4,** with two advantages against the weak PRF under `m` keys in place of 2m under one key. -/
def Theorem4Many : Prop := ∀ (X Key S F Sh C Sd Z P K : Type) [Field F] [Fintype F] [AddCommGroup Sh] [Fintype Key] [Nonempty Key]
    [Fintype S] [Nonempty S] [Fintype Sd] [Nonempty Sd] [Inhabited C] (V : Z → Type) (N : ℕ) [NeZero N] (c : Cipher Key F Sh)
    (Γ : System (c.rel (S := S)) V P K) (read : K → Key × Key) (dig : Placed S F C → F) (le : F → F → Bool)
    (cutA : List (AnchorRow F) → List (List (AnchorRow F))) (cut : List (CarryRow F Sh) → List (List (CarryRow F Sh)))
    (first : ℕ) (hidden : X → Prop) (ν : (z : Z) → PMF (V z)) (εzk : ℕ → ℕ → ℝ) (g np nv ns q n m a q' : ℕ)
    (A : Attacker X Key S F Sh C P Sd V N),
  let T b := run c dig le cutA cut first hidden b A
  Setting F Sh → (unif F).map c.cut = unif Key →
  ¬ Γ.once → Γ.Lawful g np nv ns → Γ.Hides ν εzk → (∀ w, read (Γ.secret w) = w) →
  (∀ l, ∀ s ∈ cutA l, s ⊆ l) → (∀ l, ∀ s ∈ cut l, s ⊆ l) → (∀ b, Front.Fits (sealed c (T b)) q n) →
  (∀ b, Law.Calls (· matches .inr (_, true, true, _)) (T b) m) → A.Fits a q' →
  |(world ν).Pr ((labelling c.E).real Γ (sealed c (T false))) - (world ν).Pr ((labelling c.E).real Γ (sealed c (T true)))| ≤
    2 * εzk (q + n * max np ns) n + 2 * N * (Fintype.card Key / Fintype.card F) +
    ∑ b, ∑ test, ∑ t : Fin N,
      |(labelling c.E).fresh (world ν) t ((labelling c.E).teller Γ read Says.pubs false test t (sealed c (T b)))| +
    ∑ b, |manyWeak (world ν) (fun k => c.E k) (sealerAll c Γ m (T b))| +
    2 * (a * N) * (q' + a * N) / Fintype.card F
/-- The distinguishers take four pairs, or `m` times four pairs. -/
def SealerCalls : Prop := ∀ (X Key S F Sh C Sd Z P K : Type) [Field F] [Fintype F] [AddCommGroup Sh] [Fintype Key] [Nonempty Key]
    [Fintype S] [Nonempty S] (V : Z → Type) (N : ℕ) (c : Cipher Key F Sh) (Γ : System (c.rel (S := S)) V P K) (m : ℕ)
    (T : Server X Key S F Sh C P Sd V N Prop),
  Law.Calls Sum.isRight (sealer c Γ m T) 4 ∧ Law.Calls Sum.isRight (sealerAll c Γ m T) m
end Vrf.Transparency.Anchored
