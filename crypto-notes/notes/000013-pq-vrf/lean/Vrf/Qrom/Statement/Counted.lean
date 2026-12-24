import Quantum.Lift.Statement.Lift
import Vrf.Core.Statement.Work
/-! # Programs that a quantum attacker plays, with their counts

The lemmas on oracles speak of a program p with Counted a o j q d h p: some quantum attacker plays p. The mark `a` names
the oracle calls, which may be made in superposition, and `o` the calls that count. `Enters` gives this for a shadow and
for a game's code around it, so the honest parties' calls count in h. -/
noncomputable section
namespace Vrf.Qrom
open Classical Common Quantum
variable {Q α β : Type} {R : Q → Type} {S : Regs}

/-- The mark of every call. -/
abbrev all : Q → Bool := fun _ => true
/-- The routine draws nothing, makes only calls that `a` marks, and at most j of them that `o` marks. -/
def Reads (a o : Q → Bool) : Prog Q R β → ℕ → Prop
  | .ret _, _ => True
  | .draw .., _ => False
  | .ask x f, j => a x ∧ (o x).toNat ≤ j ∧ ∀ r, Reads a o (f r) (j - (o x).toNat)
/-- An attacker with q slots in d layers, j counted calls in a routine and h counted classical calls has p's law under
every host. -/
def Counted (a o : Q → Bool) (j q d h : ℕ) (p : Prog Q R α) : Prop :=
  ∃ B : Attacker Unit Q R α, B.Meets o (Reads a o · j) q d h ∧ Same p (B.shadow ())

/-- A shadow is counted. So is code around it that answers each oracle call from k counted calls below and its state,
with no draw and no trace, and makes n₁, n₂ and n₃ counted calls in its first step, its answers to messages and its last step. -/
def Enters : Prop := ∀ (I Q α : Type) (R : Q → Type) (A : Attacker I Q R α) o j q d h, A.Caps o j q d h →
  (∀ i (a m : Q → Bool), (∀ x, o x → a x) → (∀ x, m x → o x) → Counted a m j q d h (A.shadow i)) ∧
  ∀ (J G β : Type) [Nonempty β] (RG : G → Type) (c : Code I R α J RG β) a m k n₁ n₂ n₃ i,
    (∀ x s, o x → ∃ f, Reads a m f k ∧ c.host x s = (·, s) <$> f) →
    Law.Spends m (c.first i) n₁ (fun y _ => Law.Own o m c.host (A.shadow y.1) y.2 n₂) → (∀ r s, Law.Calls m (c.last r s) n₃) →
    Counted a m (j * k) q d (n₁ + n₂ + n₃ + k * h) (c.run A.shadow i)
/-- Classical programs are counted, counts may grow, a classical step may follow, and oracles may be computed from
oracles below, where counted calls below answer counted calls alone. -/
def Closed : Prop := ∀ (Q α : Type) (R : Q → Type) (p : Prog Q R α) a o,
  (∀ h, Law.Calls o p h → Counted a o 0 0 0 h p) ∧ ∀ j q d h, Counted a o j q d h p →
  (∀ j' q' d' h', j ≤ j' → q ≤ q' → d ≤ d' → h ≤ h' → Counted a o j' q' d' h' p) ∧ (∀ p', Same p' p → Counted a o j q d h p') ∧
  (∀ (β : Type) (f : α → Prog Q R β) n, (∀ y, Law.Calls o (f y) n) → Counted a o j q d (h + n) (p >>= f)) ∧
  ∀ (G : Type) (RG : G → Type) (f : (x : Q) → Prog G RG (R x)) a' o' k, (∀ x, Reads a' o' (f x) (if o x then k else 0)) →
    Counted a' o' (j * k) q d (k * h) (p.via f)

/-! ## A budget for each oracle -/
/-- As Caps for the oracle that o marks, where a layer whose routines do not call that oracle costs nothing. -/
def Budget (a o : Q → Bool) (j : ℕ) : Tree S Q R α → (q d h : ℕ) → Prop
  | .ret _, _, _, _ => True
  | .draw p k, q, d, h => ∀ b ∈ p.support, Budget a o j (k b) q d h
  | .ask x k, q, d, h => (o x).toNat ≤ h ∧ ∀ r, Budget a o j (k r) q d (h - (o x).toNat)
  | .act _ op k, q, d, h => ∑ i, (op i).conjTranspose * op i = 1 ∧ ∀ i, Budget a o j (k i) q d h
  | .layer l f k, q, d, h => ((∀ x, Reads a o (f x) 0) ∧ Budget a o j k q d h) ∨
      ((∀ x, Reads a o (f x) j) ∧ l.card ≤ q ∧ 1 ≤ d ∧ Budget a o j k (q - l.card) (d - 1) h)
/-- Each lemma on one oracle holds at the budget for that oracle. -/
def Budgets : Prop := ∀ (Q α : Type) (R : Q → Type) (S : Regs) (t : Tree S Q R α) ψ a o j q d h,
  mass ψ = 1 → Budget a o j t q d h → Counted a o j q d h (t.shadow ψ)
/-- Works on several oracles add to at most the whole work, so the errors sqrt(W_i ε_i) add to at most sqrt(W Σ ε_i). -/
def Adds : Prop := ∀ (ι : Type) [Fintype ι] (qs ds hs : ι → ℕ) (ε : ι → ℝ) (q d h : ℕ), ∑ i, qs i ≤ q → (∀ i, ds i ≤ d) →
  ∑ i, hs i ≤ h → (∀ i, 0 ≤ ε i) → ∑ i, Core.work (qs i) (ds i) (hs i) ≤ Core.work q d h ∧
    ∑ i, √(Core.work (qs i) (ds i) (hs i) * ε i) ≤ √(Core.work q d h * ∑ i, ε i)
end Vrf.Qrom
