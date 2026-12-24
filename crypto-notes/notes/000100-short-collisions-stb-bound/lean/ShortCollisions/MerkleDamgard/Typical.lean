import ShortCollisions.MerkleDamgard.Graph

/-!
# What the offline graph typically looks like

Each bound for Merkle–Damgård hashing comes from a property that the edges of any `S` stateless runs have, except with probability
`N ^ (-4 S)`. In proving it one may assume that whatever is shared by many runs appears in one of the first few.
-/

noncomputable section
namespace ShortCollisions.MD
open Fintype

variable {V Block α : Type} {S : ℕ}

/-- If none of the first `r'` runs has the item, then at most `c r / (r' + 1)` of the first `r` runs have it. -/
def SeenEarly (c : ℝ) (has : Fin S → Prop) : Prop := ∀ r' r : ℕ, r ≤ S → (∀ ρ : Fin S, ρ < r' → ¬has ρ) →
  (r' + 1) * (count fun ρ : Fin S => ρ < r ∧ has ρ) ≤ c * r

variable (runs : Fin S → Strategy (V × Block) V α) (T : ℕ) (H : V × Block → V)

/-- The offline edges. -/
def edges (x : V × Block) : Prop := ∃ ρ, (runs ρ).Asks H T x

/-- `v` is an endpoint of an edge of the run `ρ`. -/
def Visits (ρ : Fin S) (v : V) : Prop := ∃ x, (runs ρ).Asks H T x ∧ (x.1 = v ∨ H x = v)

/-- Every edge and every vertex that many runs share is seen early. -/
def Light [Fintype V] : Prop := (∀ x, SeenEarly (20 * lg (card V)) fun ρ => (runs ρ).Asks H T x) ∧
  ∀ v, SeenEarly (20 * lg (card V)) fun ρ => Visits runs T H ρ v

/-- Whatever the `S` runs of `T` queries are, their graph is light without having the property `P` with probability at most
`N ^ (-4 S)`. -/
def Typically (V Block : Type) [Fintype V] [Nonempty V] [Finite Block] (S T : ℕ)
    (P : (V × Block → V) → (V × Block → Prop) → Prop) : Prop :=
  ∀ (α : Type) (runs : Fin S → Strategy (V × Block) V α),
    ((unif (V × Block → V)).pr fun H => Light runs T H ∧ ¬P H (edges runs T H)) ≤ (card V : ℝ)⁻¹ ^ (4 * S)

/-- The same with `N ^ (-5 S)`, which leaves room for one more exception. -/
def Overwhelmingly (V Block : Type) [Fintype V] [Nonempty V] [Finite Block] (S T : ℕ)
    (P : (V × Block → V) → (V × Block → Prop) → Prop) : Prop :=
  ∀ (α : Type) (runs : Fin S → Strategy (V × Block) V α),
    ((unif (V × Block → V)).pr fun H => Light runs T H ∧ ¬P H (edges runs T H)) ≤ (card V : ℝ)⁻¹ ^ (5 * S)

theorem Typically.mono [Fintype V] [Nonempty V] [Finite Block] {T : ℕ} {P P' : (V × Block → V) → (V × Block → Prop) → Prop}
    (h : Typically V Block S T P) (imp : ∀ H G, P H G → P' H G) : Typically V Block S T P' := fun α runs =>
  (Law.pr_mono _ fun _ h => ⟨h.1, mt (imp _ _) h.2⟩).trans (h α runs)

theorem count_edges_le [Fintype V] [Fintype Block] : count (edges runs T H) ≤ S * T :=
  (count_le_card_of_surj (fun p : Fin S × Fin T => (runs p.1).query H p.2) fun _ ⟨ρ, t, lt, e⟩ => ⟨(ρ, ⟨t, lt⟩), e.symm⟩).trans
    (by simp)

variable [Fintype V] [Nonempty V] [Finite Block]

/-- The offline queries, in their natural order. -/
abbrev offlineQueries : Exploration (randomFunction (V × Block) V) (Fin S × Fin T) := .ofRuns _ runs T

variable {runs T H} {H' : V × Block → V}

theorem reveals_eq_edges : (offlineQueries runs T).Reveals H = edges runs T H := by
  ext x
  simp only [Exploration.Reveals, Model.sameEdge_function]
  exact ⟨fun ⟨p, e⟩ => ⟨p.1, p.2, p.2.2, e.symm⟩, fun ⟨ρ, t, lt, e⟩ => ⟨(ρ, ⟨t, lt⟩), e.symm⟩⟩

end ShortCollisions.MD
