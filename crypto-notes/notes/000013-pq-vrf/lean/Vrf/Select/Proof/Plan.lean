import Vrf.Select.Statement.Select
/-! # Processes on tables, and the two core claims

A process is a tree of steps. A step has branches, and each branch applies a linear map that may read the table g. The
final vector of a path is a function of g, so runs on different tables can be added and subtracted. All points of the
finite set X count here. -/
noncomputable section
namespace Vrf.Select
open Classical Common Function Vrf.Qrom
open scoped ENNReal
variable {X B α : Type} {V : X → Type}

/-- A step reads no point, the one point x on all basis states, or at most k points on each basis state. -/
inductive Kind (X : Type) | free | ask (x : X) | layer (k : ℕ)
inductive Skel (X α : Type) : Type 1
  | ret (a : α)
  | node (ι : Type) (κ : Kind X) (k : ι → Skel X α)
abbrev Vec (B : Type) := B → ℂ
/-- The squared norm. -/
def nsq [Fintype B] (ψ : Vec B) : ℝ≥0∞ := ∑ b, ‖ψ b‖ₑ ^ 2
structure Step (V : X → Type) (B ι : Type) where
  (op : ι → Table V → Vec B →ₗ[ℂ] Vec B) (touch : B → Finset X)
def Kind.Allows : Kind X → Finset X → Prop | .free, s => s = ∅ | .ask x, s => s ⊆ {x} | .layer k, s => s.card ≤ k
/-- The step does not raise the norm, and on a basis state it reads the points of touch alone. -/
structure Step.Ok [Fintype B] {ι : Type} (κ : Kind X) (s : Step V B ι) : Prop where
  norm : ∀ g ψ, ∑' i, nsq (s.op i g ψ) ≤ nsq ψ
  near : ∀ i g x v ψ, (∀ b, x ∈ s.touch b → ψ b = 0) → s.op i (update g x v) ψ = s.op i g ψ
  allows : ∀ b, κ.Allows (s.touch b)
namespace Skel
def Path : Skel X α → Type | ret _ => Unit | node ι _ k => Σ i : ι, (k i).Path
def out : (T : Skel X α) → T.Path → α | ret a, _ => a | node _ _ k, π => (k π.1).out π.2
/-- On each path: widths of sum q at most in d layers at most, and h classical calls at most. -/
def Caps : Skel X α → (q d h : ℕ) → Prop
  | ret _, _, _, _ => True
  | node _ .free k, q, d, h => ∀ i, (k i).Caps q d h
  | node _ (.ask _) k, q, d, h => 1 ≤ h ∧ ∀ i, (k i).Caps q d (h - 1)
  | node _ (.layer w) k, q, d, h => w ≤ q ∧ 1 ≤ d ∧ ∀ i, (k i).Caps (q - w) (d - 1) h
def Ops (V : X → Type) (B : Type) : Skel X α → Type | ret _ => Unit | node ι _ k => Step V B ι × ∀ i, (k i).Ops V B
def Ok [Fintype B] : (T : Skel X α) → T.Ops V B → Prop
  | ret _, _ => True
  | node _ κ k, P => P.1.Ok κ ∧ ∀ i, (k i).Ok (P.2 i)
/-- The final vector of a path. -/
def fin : (T : Skel X α) → T.Ops V B → Table V → T.Path → Vec B →ₗ[ℂ] Vec B
  | ret _, _, _, _ => .id
  | node _ _ k, P, g, π => ((k π.1).fin (P.2 π.1) g π.2).comp (P.1.op π.1 g)
/-- The mean of the score φ. -/
def score [Fintype X] [∀ x, Fintype (V x)] [Fintype B] (ν : (x : X) → PMF (V x)) (T : Skel X α) (P : T.Ops V B) (ψ : Vec B)
    (φ : Table V → α → ℝ≥0∞) : ℝ≥0∞ := mean (tables ν) fun g => ∑' π, φ g (T.out π) * nsq (T.fin P g π ψ)
end Skel

/-- The selection lemma on processes. -/
def CoreTuples : Prop := ∀ (X Y B α : Type) (V : X → Type) [Fintype X] [∀ x, Fintype (V x)] [Fintype B] ν (t : ℕ)
  (C : Places V Y t) (S : Set (Fin t → Y)) (T : Skel X α) (P : T.Ops V B) ψ (points : α → Option (Fin t → X)) (q d h : ℕ),
  C.Ok ν all → T.Caps q d h → T.Ok P → nsq ψ ≤ 1 →
  T.score ν P ψ (fun g y => ind (∃ z, points y = some z ∧ C.Hit S g z)) ≤ .ofReal (Core.work q d (h + 1) ^ t) * C.density S
/-- The chain lemma on processes, where each point is its own cell. A transcript names a point for each digest that it uses. -/
def CoreDigests (apart : Prop) (bound : (W ε M : ℝ) → ℕ → ℝ) : Prop := ∀ (X B α : Type) (V : X → Type) [Fintype X] [∀ x, Fintype (V x)] [Fintype B] (J : ℕ) (D : Fin J → Type)
  [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] (ν : (x : X) → PMF (V x)) (uses : X → Fin J → Prop) (kind : X → Fin J → Prop)
  (digest : (i : Fin J) → (x : X) → V x → D i) (want : (i : Fin J) → (Fin J → Option X) → X → D i)
  (lucky : Table V → (Fin J → Option X) → X → Prop) (T : Skel X α) (P : T.Ops V B) ψ
  (script : α → Option ((Fin J → Option X) × X)) (q d h : ℕ) (ε M : ℝ), 0 ≤ ε → 0 < M → (∀ i, M ≤ Fintype.card (D i)) →
  (apart → ∀ x i i', kind x i → kind x i' → i = i') → (∀ x i, kind x i → (ν x).map (digest i x) = unif (D i)) →
  (∀ i m m' z, (∀ l, i < l → m l = m' l) → want i m z = want i m' z) → (∀ g m z, lucky g m z → ∀ i, m i ≠ some z) →
  (∀ g m z, mean (ν z) (fun v => ind (lucky (update g z v) m z)) ≤ .ofReal ε) → T.Caps q d h → T.Ok P → nsq ψ ≤ 1 →
  T.score ν P ψ (fun g y => ind (∃ m z, script y = some (m, z) ∧ lucky g m z ∧ ∀ i,
    if uses z i then ∃ x, m i = some x ∧ kind x i ∧ digest i x (g x) = want i m z else m i = none)) ≤
    .ofReal (bound (Core.work q d (h + 1)) ε M J)
end Vrf.Select
