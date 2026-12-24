import MirrorTheory.Systems.Stars
/-!
# There is a threshold

An unknown that occurs in no equation multiplies both the number of solutions and its average by `N - p`. So a bound that fails
for some number of unknowns fails for every larger number up to `N`.
-/
noncomputable section
open Finset Function
open Fintype (card)

namespace MirrorTheory

namespace Glued
variable {G V : Type} [Group G] {k : ℕ} (X : Glued G V (Fin k))

/-- One more point, which is glued to nothing. -/
def addPoint : Glued G (Option V) (Fin (k + 1)) where
  part a := a.elim 0 fun a => (X.part a).succ
  offset a := a.elim 1 X.offset

theorem addPoint_nonDegenerate (h : X.NonDegenerate) : X.addPoint.NonDegenerate
  | none, none, _, _ => rfl
  | none, some _, part, _ => (Fin.succ_ne_zero _ part.symm).elim
  | some _, none, part, _ => (Fin.succ_ne_zero _ part).elim
  | some a, some b, part, offset => congrArg some (h a b (Fin.succ_inj.1 part) offset)

theorem addPoint_surjective (h : X.part.Surjective) : X.addPoint.part.Surjective :=
  Fin.cases ⟨none, rfl⟩ fun j => let ⟨a, ha⟩ := h j; ⟨some a, congrArg Fin.succ ha⟩

variable [Fintype V]

theorem card_addPoint_points_le {ξ : ℝ} (one : 1 ≤ ξ) (h : ∀ j, #(X.points j) ≤ ξ) (j : Fin (k + 1)) :
    #(X.addPoint.points j) ≤ ξ := by
  have mem (a j) : a ∈ X.addPoint.points j ↔ (a.elim 0 fun a => (X.part a).succ) = j :=
    mem_filter.trans (and_iff_right (mem_univ a))
  induction j using Fin.cases with
  | zero => rwa [show X.addPoint.points 0 = {none} by ext (_ | a) <;> simp [mem], card_singleton, Nat.cast_one]
  | succ j =>
    rw [show X.addPoint.points j.succ = (X.points j).map .some by ext (_ | a) <;> rw [mem] <;> simp [points, eq_comm], card_map]
    exact h j

/-- The new point must avoid all the old ones. -/
theorem noCollision_addPoint_le [Fintype G] : X.addPoint.noCollision ≤ X.noCollision * (1 - card V / card G) := by
  classical
  rw [noCollision, ← law_id, law_finCons, Law.pr_bind]
  simp only [Law.pr_eq, ex_law]
  rw [Law.ex_comm, noCollision, Law.pr_eq, ← Law.ex_mul_const]
  refine Law.ex_mono _ fun g => ?_
  have old (x : G) : X.addPoint.throw (Fin.cons x g) ∘ some = X.throw g := by ext; simp [throw, addPoint]
  rw [← Law.pr_eq]
  split_ifs with h
  · rw [one_mul, ← card_univ (α := V), ← card_image_of_injective _ h, ← pr_unif_mem, ← Law.pr_not]
    refine Law.pr_mono _ fun x injective hit => ?_
    obtain ⟨a, -, rfl⟩ := mem_image.1 hit
    exact Option.some_ne_none a (injective (by simp [throw, addPoint]))
  · rw [zero_mul, Law.pr_eq_zero _ fun x injective => h (old x ▸ Injective.comp injective (Option.some_injective V))]

end Glued

variable {c ξ : ℝ} {n p : ℕ}

theorem BoundHolds.of_succ (h : BoundHolds c n ξ (p + 1)) (hn : n ≠ 0) (hξ : 1 ≤ ξ) (hp : p < 2 ^ n) : BoundHolds c n ξ p := by
  intro e S acyclic nonDegenerate small
  have N_eq : card (BitStrings n) = 2 ^ n := by simp
  have : Nontrivial (BitStrings n) := Fintype.one_lt_card_iff_nontrivial.1 (N_eq ▸ Nat.one_lt_two_pow hn)
  obtain ⟨k, X, hX, onto, components, count⟩ := S.exists_glued acyclic nonDegenerate
  obtain ⟨e', S', acyclic', nonDegenerate', components', count'⟩ :=
    X.addPoint.exists_system (X.addPoint_nonDegenerate hX) (X.addPoint_surjective onto) (p := p + 1) (by simp)
  have small' : S'.maxSize ≤ ξ := (Nat.le_floor_iff (by linarith)).1 <| Finset.sup_le fun A hA => Nat.le_floor <| by
    obtain ⟨j, hj⟩ := components' A hA
    exact hj ▸ X.card_addPoint_points_le hξ (fun j => (Nat.cast_le.2 (le_sup (f := (#·)) (components j))).trans small) j
  have larger := h e' S' acyclic' nonDegenerate' small'
  have fewer := X.noCollision_addPoint_le
  simp only [count, count', System.average, Fintype.card_fin, N_eq, ← mul_div_assoc] at larger fewer ⊢
  generalize 2 ^ n = N at hp larger fewer
  have N_pos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  rw [div_le_div_iff_of_pos_right (by positivity)] at larger ⊢
  refine le_of_mul_le_mul_left (a := (N - p : ℝ)) ?_ (sub_pos.2 (Nat.cast_lt.2 hp))
  calc (N - p : ℝ) * (c * N.descFactorial p) = c * N.descFactorial (p + 1) := by
        rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hp.le]; ring
    _ ≤ X.noCollision * (1 - p / N) * N ^ (p + 1) := larger.trans (by gcongr)
    _ = (N - p) * (X.noCollision * N ^ p) := by rw [pow_succ]; field_simp

/-- If the bound fails anywhere, then the first number of unknowns for which it fails is a threshold. -/
theorem exists_threshold (hn : n ≠ 0) (hξ : 1 ≤ ξ) (hp : p ≤ 2 ^ n) (fails : ¬BoundHolds c n ξ p) :
    ∃ p₀ ≤ p, IsThreshold c n ξ p₀ := by
  classical
  have h : ∃ p, ¬BoundHolds c n ξ p := ⟨p, fails⟩
  refine ⟨Nat.find h, Nat.find_min' h fails, (Nat.find_min' h fails).trans hp, fun q hq =>
    ⟨fun holds => lt_of_not_ge fun le => ?_, fun lt => not_not.1 (Nat.find_min h lt)⟩⟩
  induction q, le using Nat.le_induction with
  | base => exact Nat.find_spec h holds
  | succ q _ ih => exact ih (by omega) (holds.of_succ hn hξ hq)

theorem IsThreshold.not_boundHolds (h : IsThreshold c n ξ p) : ¬BoundHolds c n ξ p := fun holds => ((h.2 p h.1).1 holds).false

end MirrorTheory
