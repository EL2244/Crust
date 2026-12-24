import CliqueToHypergraph.Ladder.StandIn

/-!
# Keeping track of the climb

All auxiliary cliques are in the graph from the start, but hidden. A learning step *reveals* one of them: from then on
the circuit adds that clique itself, so it may use it. Since a circuit need not be uniform, we reveal the best one.
-/

noncomputable section

namespace CliqueToHypergraph

open Complexity Finset Function

/-- The data of the ladder. -/
structure Setting (α : ℝ) (h n Γ : ℕ) extends LadderBounds α h n Γ where
  Clique : Type
  /-- The law of the real clique, and of each auxiliary one. -/
  π : Law Clique
  inner : Clique → Finset (Inner h n)
  sparse : ∀ X ∈ π.support, ∀ b, (inPart (inner X) b).card ≤ 2 * √n
  predicts : Clique → (Row h n → ℝ) → Prop
  run : ℕ
  exponent : ℕ
  learnable : ∀ X, Learnable Γ run exponent (predicts X)
  costs : Costs α h n run (1000 * Γ ^ 3)

variable {α : ℝ} {h n Γ : ℕ} (L : Setting α h n Γ)

namespace Setting

/-- The number of auxiliary cliques: `1000 Γ³` for each stage. -/
def cliques (_ : Setting α h n Γ) : ℕ := h * (1000 * Γ ^ 3)

/-- The cost of the memory after `used` learning steps. -/
def memory (used : ℕ) : ℕ := used * L.costs.rung ^ L.exponent

/-- The cost of computing any function of the ladder from the graph. -/
def total : ℕ := (2 * L.costs.rung + 1) * (L.memory L.cliques + 1)

/-- The clique has its share of vertices in every inner part. -/
def Typical (X : L.Clique) : Prop := ∀ b, α * √n ≤ (inPart (L.inner X) b).card

/-- The two ways to win. The score `r` responds to the clique, and is either unpredictable or very quiet. -/
def Useful (X : L.Clique) (r : Row h n → ℝ) : Prop :=
  α ^ (6 * h) ≤ |response (α ^ 3) (· ∈ L.inner X) r| ∧ (¬ L.predicts X r ∨ normSq r ≤ 2000 / 2 ^ h.choose 2)

/-- The score `f` has a response of at least `β` to the clique. -/
def Responds (β : ℝ) (f : GraphScore h n) (X : L.Clique) (H : InnerGraph h n) : Prop :=
  β ≤ response (α ^ 3) (· ∈ L.inner X) (f H)

end Setting

/-- The state after `a` stages and at most `used` learning steps. -/
structure Progress (a used : ℕ) where
  /-- The number of auxiliary cliques that have not been revealed. -/
  hidden : ℕ
  /-- The remainders of the earlier stages. -/
  listed : Finset (GraphScore h n)
  hidden_le : hidden ≤ L.cliques
  le_hidden : L.cliques ≤ hidden + used
  few : listed.card ≤ a
  easy : ∀ r ∈ listed, EasyReal L.total (uncurry r) ∧ ∀ H y, |r H y| ≤ 1

namespace Progress

variable {L} {a used : ℕ} (P : Progress L a used)

/-- The probability that a typical clique either has a useful score on the list already or satisfies `E`. -/
def chance (E : L.Clique → InnerGraph h n → Prop) : ℝ :=
  L.π.ex fun X => ((crowd L.π L.inner P.hidden).map (addClique (L.inner X))).pr fun H =>
    L.Typical X → (∃ r ∈ P.listed, L.Useful X (r H)) ∨ E X H

/-- The law of the graph, with the real clique and the hidden ones. -/
def graph : Law (InnerGraph h n) := crowd L.π L.inner (P.hidden + 1)

/-- The probability that the real clique predicts `r`. -/
def exposure (r : GraphScore h n) : ℝ :=
  L.π.ex fun X => ((crowd L.π L.inner P.hidden).map (addClique (L.inner X))).pr fun H => L.predicts X (r H)

theorem chance_le_one (E : L.Clique → InnerGraph h n → Prop) : P.chance E ≤ 1 :=
  Law.ex_le_const _ fun _ => Law.pr_le_one _ _

/-- A step that reveals nothing. -/
def idle : Progress L a (used + 1) := { P with le_hidden := P.le_hidden.trans (by omega) }

open Classical in
/-- One of the hidden cliques turns out to be `D`. -/
def reveal (D : L.Clique) : Progress L a (used + 1) where
  hidden := P.hidden - 1
  listed := P.listed.image fun r H => r (addClique (L.inner D) H)
  hidden_le := (Nat.sub_le _ _).trans P.hidden_le
  le_hidden := P.le_hidden.trans (by omega)
  few := card_image_le.trans P.few
  easy := forall_mem_image.2 fun r hr =>
    ⟨(P.easy r hr).1.rewire (((isProj_addClique _).comp IsProj.id.fst).prodMk IsProj.id.snd),
      fun _ => (P.easy r hr).2 _⟩

open Classical in
/-- Put one more score on the list. -/
def list (r : GraphScore h n) (easy : EasyReal L.total (uncurry r)) (bounded : ∀ H y, |r H y| ≤ 1) :
    Progress L (a + 1) used :=
  { P with
    listed := insert r P.listed
    few := (card_insert_le _ _).trans (Nat.succ_le_succ P.few)
    easy := (forall_mem_insert _ _ _).2 ⟨⟨easy, bounded⟩, P.easy⟩ }

theorem ex_chance_reveal (left : 0 < P.hidden) (E : L.Clique → InnerGraph h n → Prop) :
    (L.π.ex fun D => (P.reveal D).chance fun X H => E X (addClique (L.inner D) H)) = P.chance E := by
  have := crowd_exchange L.π L.inner (P.hidden - 1) fun X H => L.Typical X → (∃ r ∈ P.listed, L.Useful X (r H)) ∨ E X H
  rw [Nat.sub_add_cancel left] at this
  refine Eq.trans ?_ this.symm
  simp only [chance, reveal, Law.pr_map, mem_image, exists_exists_and_eq_and]

theorem ex_graph_reveal (left : 0 < P.hidden) (φ : InnerGraph h n → ℝ) :
    (L.π.ex fun D => (P.reveal D).graph.ex fun H => φ (addClique (L.inner D) H)) = P.graph.ex φ := by
  simp only [graph, reveal, Nat.sub_add_cancel left]
  rfl

/-- **Lemma 5.7.** The next auxiliary clique is exactly as likely to predict a score as the real clique is. -/
theorem ex_predicts_reveal (left : 0 < P.hidden) (r : GraphScore h n) :
    (L.π.ex fun D => (P.reveal D).graph.pr fun H => L.predicts D (r (addClique (L.inner D) H))) = P.exposure r := by
  simp only [graph, reveal, Nat.sub_add_cancel left]
  rfl

/-- At the end, the circuit can plant the cliques that are still hidden by itself. -/
theorem exists_none_hidden : ∃ (used' : ℕ) (P' : Progress L a used'), P'.hidden = 0 ∧
    (P.chance fun _ _ => False) ≤ P'.chance fun _ _ => False := by
  induction hm : P.hidden generalizing used with
  | zero => exact ⟨used, P, hm, le_rfl⟩
  | succ m ih =>
    obtain ⟨D, best⟩ := L.π.exists_ex_le fun D => (P.reveal D).chance fun _ _ => False
    obtain ⟨_, P', none, le⟩ := ih (P.reveal D) (by simp [reveal, hm])
    exact ⟨_, P', none, (P.ex_chance_reveal (by omega) _).ge.trans (best.trans le)⟩

end Progress

end CliqueToHypergraph
