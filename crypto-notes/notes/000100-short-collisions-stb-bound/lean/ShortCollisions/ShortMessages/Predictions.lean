import ShortCollisions.MerkleDamgard.Typical

/-!
# Predictions

The edges of the first `r'` of `r` runs are *old*, and the others are *recent*. A prediction knows the old edges, executes a few
runs, and names a small set for each of a few answers that they receive. It takes no notice of the other runs.

The paper's predictions name single values, so one of ours stands for several of those. Our hitting sets consist of edges, where the
paper's consist of their tails.
-/

noncomputable section
namespace ShortCollisions.MD.Short
open Fintype

/-- `r` runs of `T` queries each, of which the first `r'` are old. -/
structure Stage (V Block α : Type) (r T : ℕ) where
  runs : Fin r → Strategy (V × Block) V α
  r' : ℕ

namespace Stage
variable {V Block α ι : Type} {r T k : ℕ} (st : Stage V Block α r T) (seq : Fin k → Fin r) (H : V × Block → V)

/-- An old run queries the edge. -/
def Old (x : V × Block) : Prop := ∃ ρ : Fin r, ρ < st.r' ∧ (st.runs ρ).Asks H T x

/-- At most `ν` runs query any one recent edge. -/
def SharedBy (ν : ℝ) : Prop := ∀ x, ¬st.Old H x → (count fun ρ => (st.runs ρ).Asks H T x) ≤ ν

/-- The query at position `p` when the runs `seq 0`, `seq 1`, … are executed. -/
def edgeAt (p : Fin k × Fin T) : V × Block := (st.runs (seq p.1)).query H p.2

/-- The edge is old, or is queried before that position. -/
def Seen (p : Fin k × Fin T) (x : V × Block) : Prop :=
  st.Old H x ∨ (∃ j < p.1, (st.runs (seq j)).Asks H T x) ∨ (st.runs (seq p.1)).Asks H p.2 x

variable {st seq H} {H' : V × Block → V} {p q : Fin k × Fin T}

/-- The answers to the old edges determine which edges are old. -/
theorem old_congr (agree : ∀ x, st.Old H x → H' x = H x) : st.Old H' = st.Old H :=
  funext fun _ => propext (exists_congr fun ρ => and_congr_right fun old => by
    rw [Strategy.asks_eq (Strategy.view_eq_iff_asks.2 fun x h => agree x ⟨ρ, old, h⟩)])

theorem old_answer_eq (agree : ∀ x, st.Old H x → H' x = H x) {ρ : Fin r} (old : ρ < st.r') (t : Fin T) :
    H' ((st.runs ρ).query H' t) = H ((st.runs ρ).query H t) :=
  Strategy.answer_eq (Strategy.view_eq_iff_asks.2 fun x h => agree x ⟨ρ, old, h⟩) t.2

/-- The edges seen before a position determine the answers at all earlier positions. -/
theorem answer_eq (agree : ∀ x, st.Seen seq H q x → H' x = H x) (before : toLex p < toLex q) :
    H' (st.edgeAt seq H' p) = H (st.edgeAt seq H p) := by
  rcases Prod.Lex.toLex_lt_toLex.1 before with lt | ⟨same, lt⟩
  · exact Strategy.answer_eq (Strategy.view_eq_iff_asks.2 fun x h => agree x (.inr (.inl ⟨_, lt, h⟩))) p.2.2
  · exact Strategy.answer_eq (t := q.2) (Strategy.view_eq_iff_asks.2 fun x h => agree x (.inr (.inr (same ▸ h)))) lt

/-- A recent edge of one of the runs is queried at a first position. -/
theorem exists_first {x : V × Block} (recent : ¬st.Old H x) {j : Fin k} (asks : (st.runs (seq j)).Asks H T x) :
    ∃ p, st.edgeAt seq H p = x ∧ ¬st.Seen seq H p x := by
  obtain ⟨i, least⟩ := exists_minimal_of_wellFoundedLT (fun i => (st.runs (seq i)).Asks H T x) ⟨j, asks⟩
  obtain ⟨t, lt, e, first⟩ := least.prop.first
  exact ⟨(i, ⟨t, lt⟩), e, fun h => h.elim recent (·.elim (fun ⟨_, earlier, asks⟩ => least.not_prop_of_lt earlier asks) first)⟩

variable [Fintype V]

/-- A prediction executes `k` runs, and for each `i` names a position and a target for its answer. The target depends only on the
edges seen before that position. -/
structure Prediction (st : Stage V Block α r T) (k : ℕ) (ι : Type) where
  seq : Fin k → Fin r
  pos : ι → Fin k × Fin T
  target : ι → (V × Block → V) → V → Prop
  fair : ∀ i H H', (∀ x, st.Seen seq H (pos i) x → H' x = H x) → target i H' = target i H
  size : ι → ℝ
  small : ∀ i H, count (target i H) ≤ size i

namespace Prediction
variable (P : st.Prediction k ι) (H : V × Block → V)

/-- The predicted edges. -/
def edge (i : ι) : V × Block := st.edgeAt P.seq H (P.pos i)

/-- At each of the positions the query is new and recent, and its answer is in the target. -/
structure Correct : Prop where
  distinct : P.pos.Injective
  new : ∀ i, ¬st.Seen P.seq H (P.pos i) (P.edge H i)
  hit : ∀ i, P.target i H (H (P.edge H i))

/-- A bound on the probability that the prediction is correct. -/
def weight [Fintype ι] : ℝ := ∏ i, 2 * (P.size i / card V)

end Prediction

/-- `X` contains a predicted edge of every correct prediction in the family. -/
def Hits {J : Type} (family : J → st.Prediction k ι) (H : V × Block → V) (X : V × Block → Prop) : Prop :=
  ∀ j, (family j).Correct H → ∃ i, X ((family j).edge H i)

end Stage
end ShortCollisions.MD.Short
