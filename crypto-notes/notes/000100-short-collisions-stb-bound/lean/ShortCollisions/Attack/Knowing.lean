import ShortCollisions.Runs.Advice
import Shared.Cryptography.Ideal.Simulation

/-!
# To win, it is enough to know a winning output

Computation is free. So to describe an attack we need only say what it stores and what it asks. It then outputs anything that wins
for every table that is consistent with what it knows.
-/

noncomputable section
namespace ShortCollisions
open Cryptography Fintype

variable {Ω Q R C Z α β : Type} {S T : ℕ}

theorem Strategy.hasQueries_view (A : Strategy Q R β) (t : ℕ) : HasQueries (A.view · t) t := by
  induction t with
  | zero => exact .const []
  | succ t ih => exact ih.bind fun l => (HasQueries.query (A.next l)).map (· :: l)

/-- Ask `q 0`, `q 1` and so on, whatever the answers are. -/
def Strategy.fixed (q : ℕ → Q) : Strategy Q R Unit := ⟨fun view => q view.length, fun _ => ()⟩

theorem Strategy.asks_fixed (q : ℕ → Q) {O : Q → R} {t : ℕ} (lt : t < T) : (fixed q).Asks O T (q t) :=
  ⟨t, lt, congrArg q (length_view _ _ _)⟩

variable [Fintype Z] [Nonempty Z] (G : Game Ω Q R C α) (stored : Ω → Z)

/-- An attack is given by what it stores, and by a function that it computes with `T` queries. -/
theorem Game.le_advantage (fits : card Z ≤ 2 ^ S) (out : Z → C → (Q → R) → α) (queries : ∀ z c, HasQueries (out z c) T) :
    (G.table.ex fun F => (G.challenge F).pr fun c => G.Wins F c (out (stored F) c (G.oracle F))) ≤ G.advantage S T := by
  obtain ⟨encode⟩ : Nonempty (Z ↪ (Fin S → Bool)) := Function.Embedding.nonempty_of_card_le (by simpa using fits)
  obtain ⟨decode, back⟩ := encode.injective.hasLeftInverse
  choose tree few run using queries
  refine le_trans (le_of_eq ?_)
    (G.ex_success_le_advantage (.pure ⟨fun F => encode (stored F), fun z => tree (decode z), fun _ => few _⟩))
  simp only [Law.ex_pure, Game.success, run, back _]

/-- The output may be left unsaid, if what is stored and what is asked determine a winning one. -/
theorem Game.knows_le_advantage [Nonempty α] (fits : card Z ≤ 2 ^ S) (A : C → Strategy Q R β) :
    (G.table.ex fun F => (G.challenge F).pr fun c => ∃ out, ∀ F', stored F' = stored F →
      (∀ q, (A c).Asks (G.oracle F) T q → G.oracle F' q = G.oracle F q) → G.Wins F' c out) ≤ G.advantage S T := by
  let Sure (z : Z) (c : C) (view : List R) (out : α) : Prop :=
    ∀ F', stored F' = z → (A c).view (G.oracle F') T = view → G.Wins F' c out
  refine le_trans (G.table.ex_mono fun F => Law.pr_mono _ fun c ⟨out, knows⟩ => ?_) (G.le_advantage stored fits _
    fun z c => ((A c).hasQueries_view T).map fun view => Classical.epsilon (Sure z c view))
  exact Classical.epsilon_spec (p := Sure (stored F) c _)
    ⟨out, fun F' same view => knows F' same (Strategy.view_eq_iff_asks.1 view)⟩ F rfl rfl

end ShortCollisions
