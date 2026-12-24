import ConstantNoise.Failure.Ranks
import ConstantNoise.Failure.Rivals
import ConstantNoise.Failure.Scores

/-!
# One block

Since the inner code is linear, the score of a symbol depends only on the error pattern and on the symbol's difference
from the true one. So the rank bounds of a block do not depend on the message.
-/

noncomputable section
namespace ConstantNoise.Failure
open Finset Parameters

abbrev BlockCode : Type := Fin P × Fin 64 → Symbol

/-- The error pattern and the inner code of a block. -/
abbrev Block : Type := Pattern × BlockCode

/-- The rows of the error pattern are words from `ν` plus fresh noise, and the inner code is uniform. -/
def blockLaw (ν : Law (Str 64)) : Law Block := (errorPattern ν).prod (unif BlockCode)

/-- The level of the symbol `u` when `v` is the true one. -/
def Block.levels (b : Block) (v u : Symbol) : ℕ := level (signSum (b.1 + encodeWith b.2 (v + u)))

/-- With these six blocks, some message would not be a candidate. -/
def Defeats (blocks : Fin 6 → Block) : Prop := ∃ v : Fin 6 → Symbol, ¬ IsCandidate (fun g => (blocks g).levels (v g)) v

theorem Block.levels_self (b : Block) (v : Symbol) : b.levels v v = level (signSum b.1) := by
  rw [Block.levels, ZModModule.add_self v, show encodeWith b.2 0 = 0 from Matrix.mulVec_zero _, add_zero]

/-- The differences between two symbols of a region. -/
def Region.differences (R : Region) : Submodule F2 Symbol := .pi {i | R.shares i} fun _ => ⊥

theorem Region.mem_differences {R : Region} {δ : Symbol} : δ ∈ R.differences ↔ ∀ i, R.shares i → δ i = 0 := Iff.rfl

theorem Region.card_differences (R : Region) : Nat.card R.differences = R.size := by
  refine (Nat.card_congr (Equiv.subtypePiEquivPi (p := fun i (b : F2) => R.shares i → b = 0))).trans (Nat.card_pi.trans ?_)
  simp only [Nat.card_eq_fintype_card]
  cases R <;> decide +kernel

/-- Under the error pattern `e`, the symbol whose difference has the codeword `y` reaches the level `l`. -/
def Reaches (e : Pattern) (l : ℕ) (y : Pattern) : Prop := l ≤ level (signSum (e + y))

/-- The wrong symbols in a region that reach the level of the true one. -/
def Block.count (b : Block) (R : Region) : ℕ := rivals (Reaches b.1 (level (signSum b.1))) R.differences b.2

theorem exists_rivals {τ ι : Type} [Fintype ι] (Test : (τ → F2) → Prop) (V : Submodule F2 (ι → F2)) (ℓ : τ → ι → F2)
    (v : ι → F2) : ∃ s : Finset (ι → F2), #s ≤ rivals Test V ℓ ∧ ∀ u ≠ v, v + u ∈ V → Test (encodeWith ℓ (v + u)) → u ∈ s := by
  classical
  refine ⟨image (v + ·) _, card_image_le, fun u ne mem test => mem_image.2 ⟨v + u, ?_, Complexity.add_add_cancel_left v u⟩⟩
  exact mem_filter.2 ⟨by simp, ⟨mem, ZModModule.sub_eq_add v u ▸ sub_ne_zero.2 ne.symm⟩, test⟩

theorem Block.fewAhead (b : Block) (v : Symbol) : FewAhead (b.levels v) v b.count := fun R => by
  obtain ⟨ahead, size, covers⟩ := exists_rivals (Reaches b.1 (level (signSum b.1))) R.differences b.2 v
  refine ⟨ahead, size, fun u ne same reaches => covers u ne (Region.mem_differences.2 fun i hi => ?_) ?_⟩
  · rw [Pi.add_apply, same i hi, CharTwo.add_self_eq_zero]
  · rwa [b.levels_self] at reaches

/-- The class of a rank bound. -/
def Block.classOf (b : Block) (kind : RankKind) : ℕ := ConstantNoise.classOf (kind.bound b.count)

/-- Some wrong symbol reaches the level `l`. -/
def Block.WrongReaches (b : Block) (l : ℕ) : Prop := ∃ δ ≠ 0, Reaches b.1 l (encodeWith b.2 δ)

end ConstantNoise.Failure
