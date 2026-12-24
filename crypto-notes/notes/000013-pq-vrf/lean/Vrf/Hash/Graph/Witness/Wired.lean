import Vrf.Hash.Graph.Proof.Serves
/-! # Pins: what the claims cover, and the predicates in their conclusions -/
noncomputable section
namespace Vrf.Hash.Graph.Witness
open Classical Common Vrf.Core
/-- The lower bounds cover each valid graph, each system and each partial order. -/
def Covers : Prop :=
  (∀ C : ∀ {V Val ι Q : Type} {R : Q → Type} [Fintype ι], HashGraph V Val ι R → System Q R → ℕ → ℕ → ℕ → Prop, Each C ↔
    ∀ (V Val ι Q : Type) (R : Q → Type) [Fintype ι] (G : HashGraph V Val ι R) (S : System Q R) (P k T : ℕ),
      G.Valid → G.Sized P k T → C G S P k T) ∧
  ∀ C : ∀ {V Val ι Q : Type} {R : Q → Type} [Fintype ι], HashGraph V Val ι R → (ι → ι → Prop) → ℕ → ℕ → ℕ → Prop, EachOrder C ↔
    ∀ (V Val ι Q : Type) (R : Q → Type) [Fintype ι] (G : HashGraph V Val ι R) (S : System Q R) (P k T : ℕ),
      G.Valid → G.Sized P k T → ∀ (may : ι → ι → Prop) [IsPartialOrder ι may] (O : Opens G S may), (∃ i, Wins (O.spy i)) ∨ C G may P k T
/-- Each of the three clauses of the law fails alone. -/
def Clauses : Prop := Law (ι := Fin 2) Eq 2 1 1 ∧ ¬ Law (ι := Fin 2) Eq 1 1 2 ∧
  Law (ι := Fin 2) (· ≤ ·) 1 1 2 ∧ ¬ Law (ι := Fin 2) (· ≤ ·) 1 1 1 ∧ ¬ Law (ι := Fin 2) Eq 2 0 1 ∧
  ∀ (ι : Type) [Fintype ι] (may : ι → ι → Prop) P k T,
    Law may P k T ↔ WidthLe may (P * 2 ^ (k - 1)) ∧ Fintype.card ι ≤ P * T * 2 ^ (k - 1) ∧ (Nonempty ι → 0 < k)
/-- `Tight`, clause by clause. -/
def Attains : Prop := ∀ (X : Type) (P h L : ℕ) (G : HashGraph Site Node (Fin (P * 2 ^ h) × Fin L) fun _ : X => Node), Tight G ↔
  G.Valid ∧ G.Sized P (h + 1) (L + h) ∧ (∀ p, (G.proof p).card = h + 1 ∧ (G.redo p).card = p.2 + 1 + h) ∧
  ∀ p, ∀ v ∈ G.reads p, ¬ G.Known {u | u ∈ G.pub ∨ ∃ p', ¬ chained p p' ∧ u ∈ G.proof p'} v
/-- `Unpredictable` binds programs and quantum attackers, and a system that a program predicts misses it at small errors. -/
def Guessed : Prop := ∀ (X : Type) (S : System X fun _ => Node) (δ ε : ℝ), (Unpredictable S δ ε ↔ ∀ a : ℕ,
    (∀ (B : Guesser S) (c : ℕ), (∀ k, Common.Law.Calls Sum.isLeft (B k) c) →
      S.chance (rom X) (S.predicts a) B ≤ 2 * ((c + a) * δ + ε) + a / 2 ^ 256) ∧
    ∀ (B : Quantum.Attacker S.Pub _ (Two (fun _ => Node) S.Reply) _) (q d c : ℕ), B.Caps Sum.isLeft 1 q d c →
      S.chance (rom X) (S.predicts a) B.shadow ≤ 2 * (2 * √(q * d * δ) + c * δ + ε) + a / 2 ^ 256) ∧
  ∀ q r : ℕ, ¬ Hides S (rom X) q r → Unpredictable S δ ε → 1 ≤ 2 * ((q + 1) * δ + ε) + 1 / 2 ^ 256

theorem clauses : Clauses := by
  refine ⟨⟨fun A _ => A.card_le_univ, by decide, fun _ => one_pos⟩, fun h => ?_, ⟨fun A a => ?_, by decide, fun _ => one_pos⟩,
    fun h => absurd h.2.1 (by decide), fun h => absurd (h.2.2 ⟨0⟩) (by decide), fun _ _ _ _ _ _ => .rfl⟩
  · exact absurd (h.1 .univ fun _ _ _ _ n => n) (by decide)
  · exact Finset.card_le_one.2 fun x hx y hy => by_contra fun n => (le_total x y).elim (a hx hy n) (a hy hx (Ne.symm n))
theorem wired : Covers ∧ Clauses ∧ Attains ∧ Guessed := by
  refine ⟨⟨fun _ => .rfl, fun _ => .rfl⟩, clauses, fun _ _ _ _ _ => .rfl, fun _ S _ _ => ⟨.rfl, fun q r n u => ?_⟩⟩
  refine by_contra fun l => n fun B c => ((u 1).1 B q fun k => (c k).1.law).trans_lt ?_
  simpa using l
end Vrf.Hash.Graph.Witness
