import ManyRounds.Definitions.Security
import ThreeXors.Definitions.GeneralTheorem
import ThreeXors.Paper.Translation.Assumptions

/-! # An instance as one string

The results that we quote give the solver an instance of the hint problem as a single string. That only reorders its bits. -/

noncomputable section
namespace ManyRounds
open Complexity Cryptography Bridges ThreeXors.Paper
open ThreeXors (prob pairs tuples)

variable {n s Z : ℕ}

private def readInstance (y : Fin (4 * (n + s + n * n) ^ 2) ⊕ Fin n × Fin 2 × Fin n → F2) :
    Description n s (n * n) × (Fin n → F2 → Str n) :=
  (.ofString (y ∘ .inl), fun i b j => y (.inr (i, b, j)))

private theorem isProj_readInstance : IsProj (readInstance (n := n) (s := s))
  | .inl ⟨i, j, v, w, _⟩ => .inl ⟨⟨.inl (entry _ (i, j, v, w)), ()⟩, rfl⟩
  | .inr ⟨i, b, j, _⟩ => .inl ⟨⟨.inr (i, b, j), ()⟩, rfl⟩

private theorem readInstance_hintString (p : Description n s (n * n) × (Fin n → F2 → Str n)) : readInstance (hintString p) = p :=
  Prod.ext (by funext i j v w; simp [readInstance, hintString, Description.ofString, Description.flatten]) rfl

private theorem hintSolved_iff [NeZero n] : ThreeXors.HintSolved n s Z ↔ ∃ A, circuits.Computes A Z ∧
    ∀ (g : Description n s (n * n)) x, 1 / 2 + 1 / (Z : ℝ) ≤ ((law (hintInstance g x)).bind A).pr (· = x 0) := by
  have success {r : ℕ} (C : Fin (r + 1) → _ → F2) (g : Description n s (n * n)) (x : Str n) :
      (1 / 2 + 1 / (Z : ℚ) ≤ prob (pairs (List.finRange (r + 1)) (tuples (tuples (ThreeXors.bits n) 2) n))
        fun ω => C ω.1 (ThreeXors.InFull.hintInstance (n := n) (s := s) g.flatten x ω.2) = ThreeXors.nth (k := n) x 0) ↔
      1 / 2 + 1 / (Z : ℝ) ≤ ((law (hintInstance g x)).bind fun p => law (C · (hintString p))).pr (· = x 0) := by
    have first : ThreeXors.nth (k := n) x 0 = x 0 := dite_eq_left (NeZero.pos n)
    rw [← Rat.cast_le (K := ℝ), first]
    refine Eq.to_iff (congrArg₂ _ (by push_cast; rfl) ?_)
    refine ((((describes_finRange (r + 1)).pairs (((describes_bits n).tuples_unif 2).tuples_unif n)).prob_eq _).trans
      (Law.pr_prod' ..)).trans (congrArg (unif (Fin n → F2 → Str n)).ex (funext fun z => ?_))
    exact congrArg (fun y => (law (C · y)).pr (· = x 0)) (hintString_hintInstance g x z).symm
  constructor
  · rintro ⟨r, C, small, solves⟩
    exact ⟨_, ⟨r, fun i p => C i (hintString p) (), fun i =>
      ((hasCircuit_unit_iff fun y => C i y ()).1 (small i)).comp_proj selects_hintString.isProj, fun _ => rfl⟩,
      fun g x => (success (fun i y => C i y ()) g x).1 (solves g.flatten x)⟩
  · rintro ⟨A, ⟨r, C, small, same⟩, solves⟩
    refine ⟨r, fun i y _ => C i (readInstance y), fun i => (hasCircuit_unit_iff _).2 ((small i).comp_proj isProj_readInstance),
      fun (c : Str _) (x : Str n) => ?_⟩
    obtain ⟨g, rfl⟩ : ∃ g : Description n s (n * n), g.flatten = c := ⟨_, Description.flatten_ofString c⟩
    exact (success (fun i y => C i (readInstance y)) g x).2 (by simpa only [readInstance_hintString, ← same] using solves g x)

theorem hintIsHard_iff {y L : ℕ} : HintIsHard y L ↔ ¬ThreeXors.HintSolved (2 ^ y) ((2 ^ y) ^ 3) (2 ^ L) := by
  simp only [HintIsHard, hintSolved_iff, not_exists, not_and, not_forall, not_le, Nat.cast_pow, Nat.cast_ofNat]

end ManyRounds
