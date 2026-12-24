import SixRounds.Six.Chains
import Shared.Cryptography.Ideal.Basic

/-!
# The points that the real world uses

The *footprint* of a run consists of one point for each round query and six for each cipher query. It is the set of queries of an
algorithm that has only `F` as its oracle.
-/

noncomputable section
namespace SixRounds.Six.Size
open Cryptography Complexity

variable {K W : Type} [AddCommGroup W] (F : Point K W → W)

/-- The points that are used to answer one query. -/
def pointsOf : K × Bool × (W × W) ⊕ Point K W → List (Point K W)
  | .inl z => (List.range 6).map fun j => (Side.ofQuery z).point F (j + 1)
  | .inr p => [p]

/-- The points that are used in a run of the distinguisher. -/
def footprint (D : Distinguisher K W) : List (Point K W) := (D.asked (realWorld F)).flatMap (pointsOf F)

variable {F}

theorem covers_of_pointsOf {S : Set (Point K W)} : ∀ {z}, (∀ p ∈ pointsOf F z, p ∈ S) → Covers F S z
  | .inl _, h => fun j hj => h _ (List.mem_map.2 ⟨j - 1, List.mem_range.2 (by omega), by rw [Nat.sub_add_cancel hj.1]⟩)
  | .inr p, h => h p (List.mem_singleton_self p)

/-- A query uses at most one point of each round. -/
theorem eq_of_mem_pointsOf {z} {p p' : Point K W} (h : p ∈ pointsOf F z) (h' : p' ∈ pointsOf F z) (same : p.1 = p'.1) :
    p = p' := by
  cases z with
  | inr => exact (List.mem_singleton.1 h).trans (List.mem_singleton.1 h').symm
  | inl z =>
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h'
    rw [List.mem_range] at hi hj
    obtain rfl : i = j := by simpa using (nthRound_eq_iff (i := i + 1) (j := j + 1) (by omega) (by omega)).1 same
    rfl

/-- Evaluate the first rounds of a chain. -/
def walk (c : Side K W) : ℕ → QueryAlg (Point K W) W (W × W)
  | 0 => .ret (c.outer, c.inner)
  | j + 1 => (walk c j).bind fun x => .ask (nthRound c.forward (j + 1), c.key, x.2) fun y => .ret (x.2, x.1 + y)

theorem walk_atMost (c : Side K W) : ∀ j, (walk c j).AtMost j
  | 0 => by simp [walk]
  | j + 1 => (walk_atMost c j).bind (by simp)

theorem run_walk (c : Side K W) (j : ℕ) : (walk c j).run F = (c.word F j, c.word F (j + 1)) := by
  induction j <;> simp [walk, Side.word, *]

theorem asked_walk (c : Side K W) (j : ℕ) : (walk c j).asked F = (List.range j).map fun j => c.point F (j + 1) := by
  induction j <;> simp [walk, run_walk, List.range_succ, Side.point, *]

variable [Module F2 W]

theorem feistel_eq_walk (z : K × Bool × (W × W)) :
    SixRounds.feistel F z = (if z.2.1 then id else Prod.swap) ((walk (.ofQuery z) 6).run F) := by
  obtain ⟨k, _ | _, x, y⟩ := z
  · simp only [SixRounds.feistel, Fin.foldr_succ, Fin.foldr_zero, ZModModule.sub_eq_add]; rfl
  · simp only [SixRounds.feistel, Fin.foldl_succ, Fin.foldl_zero]; rfl

/-- The footprint is read by an algorithm with at most `6 q` queries to `F`. -/
theorem exists_reader (D : Distinguisher K W) {q : ℕ} (hD : D.AtMost q) :
    ∃ A : QueryAlg (Point K W) W Bool, A.AtMost (6 * q) ∧ ∀ F, A.asked F = footprint F D := by
  induction D generalizing q with
  | ret a => exact ⟨.ret a, by simp [footprint]⟩
  | ask z k ih =>
    obtain _ | q := q
    · simp at hD
    choose A few asked using fun y => ih y (QueryAlg.atMost_ask_succ.1 hD y)
    cases z with
    | inr p => exact ⟨.ask p fun y => A (.inr y), (QueryAlg.atMost_ask_succ.2 fun _ => few _).mono (by omega),
        by simp [asked, footprint, pointsOf]⟩
    | inl z =>
      refine ⟨(walk (.ofQuery z) 6).bind fun y => A (.inl ((if z.2.1 then id else Prod.swap) y)),
        ((walk_atMost _ 6).bind fun _ => few _).mono (by omega), fun F => ?_⟩
      rw [QueryAlg.asked_bind, ← feistel_eq_walk, asked, asked_walk]
      rfl

end SixRounds.Six.Size
