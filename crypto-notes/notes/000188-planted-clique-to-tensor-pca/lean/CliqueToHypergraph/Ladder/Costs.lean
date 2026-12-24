import CliqueToHypergraph.Ladder.Crowd
import CliqueToHypergraph.Circuits.Predictor

/-!
# The cost starts over on every rung

Whatever has been learned about the graph is kept in a memory. Filling the memory gets dearer as the ladder goes on, but
only by a fixed amount for each learning step. Once it is filled, a stand-in has the same cost at every stage.
-/

noncomputable section

namespace CliqueToHypergraph

open Complexity Finset Function

variable {h n : ℕ}

/-- The part of the score `f` that the stand-in `clip q` leaves over, scaled to `[-1, 1]`. -/
def remainder (f q : Row h n → ℝ) (y : Row h n) : ℝ := (f y - clip (q y)) / 2

/-- Bounds on the cost of evaluating, from any memory, the functions of one rung. They do not depend on the stage. -/
structure Costs (α : ℝ) (h n run steps : ℕ) where
  /-- What one learning step adds to the stand-in. -/
  piece : ℕ
  /-- The clipped sum of at most `steps` pieces. -/
  standIn : ℕ
  /-- A score that is built on a stand-in. -/
  score : ℕ
  easy_piece {M : Type} [Bits M] {ψ : M → Row h n → ℝ} (a : ℕ) (rest : Row h n) : EasyReal run (uncurry ψ) →
    EasyReal piece fun z : M × Row h n => oddPart a rest (ψ z.1) z.2
  easy_standIn {X : Type} [Bits X] {q : X → ℝ} : EasyReal (steps * piece) q → EasyReal standIn fun x => clip (q x)
  easy_score {M : Type} [Bits M] {g : M → Row h n → ℝ} (a : Fin h) : EasyReal (standIn + 1) (uncurry g) →
    EasyReal score fun z : (M × InnerGraph h n) × Row h n => nextScore α a (g z.1.1) z.1.2 z.2

/-- A bound on the cost of every function of a rung. -/
def Costs.rung {α : ℝ} {run steps : ℕ} (c : Costs α h n run steps) : ℕ := c.score + c.standIn + run + 1

theorem localCirc_twist {X : Type} [Bits X] {s : ℕ} {H : X → InnerGraph h n} (hH : LocalCirc H s) (v : Inner h n)
    (U : Fin h → Bool) (u : Inner h n) : LocalCirc (fun x => twist (H x) v U u) (0 + s + 1) := by
  unfold twist
  split_ifs
  exacts [localCirc_op or (IsProj.const _).localCirc (localCirc_apply hH _), (IsProj.const _).localCirc]

/-- The costs are polynomial, as long as the number `2 ^ h` of twists is. -/
theorem exists_costs : ∃ K : ℕ, ∀ (α : ℝ) (h n Z steps : ℕ), 2 ≤ Z → n ≤ Z → 2 ^ h ≤ Z → steps ≤ Z →
    ∃ c : Costs α h n Z steps, c.rung ≤ Z ^ K := by
  apply Exists.intro
  intro α h n Z steps hZ hn hh hsteps
  apply Exists.intro
  case h.w =>
    apply Costs.mk
    case easy_piece =>
      intro M _ ψ a rest hψ
      simp only [oddPart, ex_unif]
      unfold splice
      easy_rules [hψ.call₂]
    case easy_standIn => exact fun hq => hq.clip
    case easy_score =>
      intro M _ g a hg
      simp only [nextScore, twisted, ex_unif]
      unfold times
      easy_rules [hg.call₂, localCirc_twist]
  dsimp only [Costs.rung]
  poly_size

/-- Bits about the pairs inside the first `a` parts, which a circuit of size `S` computes. -/
structure Memory (h n a S : ℕ) where
  Data : Type
  [bits : Bits Data]
  store : InnerGraph h n → Data
  small : HasCirc store S
  reads : ReadsFirst a store

attribute [instance] Memory.bits

namespace Memory

variable {a S s : ℕ} (mem : Memory h n a S) {f : GraphScore h n}

/-- Once the memory is filled, the score `f` costs only `s`. -/
def Gives (s : ℕ) (f : GraphScore h n) : Prop :=
  ∃ F : mem.Data → Row h n → ℝ, EasyReal s (uncurry F) ∧ f = fun H => F (mem.store H)

variable {mem}

theorem Gives.mono {t : ℕ} (hf : mem.Gives s f) (le : s ≤ t) : mem.Gives t f :=
  let ⟨F, easy, e⟩ := hf
  ⟨F, easy.mono le, e⟩

theorem Gives.reads (hf : mem.Gives s f) : ReadsFirst a f := by
  obtain ⟨F, -, rfl⟩ := hf
  exact fun _ _ same => congrArg F (mem.reads same)

/-- The cost of the score from scratch. -/
theorem Gives.easy (hf : mem.Gives s f) : EasyReal ((2 * s + 1) * (S + 1)) (uncurry f) := by
  obtain ⟨F, easy, rfl⟩ := hf
  exact easy.call₂ (mem.small.comp_proj IsProj.id.fst).localCirc (localCirc_wires IsProj.id.snd)

end Memory

theorem isProj_addClique (Y : Finset (Inner h n)) : IsProj (addClique Y) := by unfold addClique; fun_prop

end CliqueToHypergraph
