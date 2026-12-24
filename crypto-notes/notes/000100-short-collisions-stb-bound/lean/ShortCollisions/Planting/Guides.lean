import ShortCollisions.Runs.Finder
import ShortCollisions.Selection.Selectors

/-!
# Where targets can be planted

A selector simulates the online run and slips its targets in as answers. It must leave the offline edges alone, and it does not
know which they are. So the hint has notes on some vertices, and these tell it of queries that are safe to answer at random. It can
follow a walk for as long as each online edge of the walk is made safe by the salt or by the head of an earlier one.
-/

noncomputable section
namespace ShortCollisions
open Real Fintype

variable {Ω Q R V I Item : Type} [Finite Ω] [Nonempty Ω] [Fintype R] [Nonempty R] [Fintype V] [Nonempty V] {M : Model Ω Q R V}

/-- Notes on each vertex, from which one can read off queries that the offline runs `E` have not made. -/
structure Guide (E : Exploration M I) (Item : Type) where
  notes : Ω → V → Item → Prop
  Safe : V → (Item → Prop) → Q → Prop
  determined : E.Determines notes
  sound : ∀ F v q, Safe v (notes F v) q → ¬E.Reveals F q

/-- The query at time `t` of the run on `a` is new, is part of the output, and is made safe by the salt or by the answer to an
earlier query of the same kind. -/
inductive Guide.Follows {E : Exploration M I} (guide : Guide E Item) {T B : ℕ} (finder : Finder Q R V T B) (F : Ω) (a : V) :
    ℕ → Prop
  | salt {t : ℕ} : t < T → M.NewAt (finder.run a) F t →
      (finder.run a).query (M.answer F) t ∈ (finder.run a).result (M.answer F) T →
      guide.Safe a (guide.notes F a) ((finder.run a).query (M.answer F) t) → Follows guide finder F a t
  | step {s t : ℕ} {v : V} : Follows guide finder F a s → s < t → t < T → M.NewAt (finder.run a) F t →
      (finder.run a).query (M.answer F) t ∈ (finder.run a).result (M.answer F) T →
      M.vertex (M.answer F ((finder.run a).query (M.answer F) s)) = v →
      guide.Safe v (guide.notes F v) ((finder.run a).query (M.answer F) t) → Follows guide finder F a t

/-- Few critical vertices are roots of the extended sequence, whatever sample queries are placed before the offline ones. The
vertices that are critical may depend on the salt and on the view, and the view may be chosen with hindsight. -/
def Offline.FewCriticalRoots {S T : ℕ} {L : ℝ} (off : Offline M S T L) (critical : Ω → V → List R → V → Prop) (k : ℝ) : Prop :=
  ∀ (H : Type) [Fintype H], card H ≤ exp L → ∀ (samples : (H → Prop) → Exploration M (Fin S × Fin T)) (hint : Ω → H → Prop)
    (a : V) (view : Ω → List R), (∀ F, (view F).length < T) →
    (off.law.ex fun F => count fun v => critical F a (view F) v ∧ ¬((samples (hint F)).append off.runs).IsAnswer F v) ≤
      k + 2 ^ 10 * L * off.law.ex fun F => count (hint F)

end ShortCollisions
