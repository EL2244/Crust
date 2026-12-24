import CircuitBounds.Switching.LongPaths
/-!
# Long paths are recognized by simple tests (Section 12.3)

As Trevisan and Xue observed, the procedure follows a given path if each candidate is skipped or queried as the path says.
That is one condition for each candidate, on the records of its cells. So a distribution of records that fools such
conjunctions has about as few long paths as the uniform one, with a loss for each conceivable path.
-/
noncomputable section
namespace CircuitBounds.Switching
open Finset
open Function (updateFinset)
variable {B Pos Tag : Type} {k Q : ℕ} {ε : ℝ}

def Table.record (z : Table B Pos Tag) (v : B × Pos) : Pos × Tag × Content := (z v.1).cell v.2

/-- `IsTest k Q T`: the property `T` is a conjunction of at most `Q` conditions, each on the records of at most `k`
cells. -/
inductive IsTest (k : ℕ) : ℕ → (Table B Pos Tag → Prop) → Prop
  | always {Q : ℕ} : IsTest k Q fun _ => True
  | and {Q : ℕ} {T P : Table B Pos Tag → Prop} (S : Finset (B × Pos)) : IsTest k Q T → #S ≤ k →
      (∀ z z' : Table B Pos Tag, (∀ v ∈ S, z.record v = z'.record v) → P z = P z') → IsTest k (Q + 1) fun z => T z ∧ P z

/-- No test accepts `μ` noticeably more often than `ν`. -/
def Fools (μ ν : Law (Table B Pos Tag)) (k Q : ℕ) (ε : ℝ) : Prop := ∀ j ≤ Q, ∀ T, IsTest k j T → μ.pr T ≤ ν.pr T + ε

variable [DecidableEq B] [DecidableEq Pos] {μ ν : Law (Table B Pos Tag)}
  {valid : (B × Pos → Tag) → Candidate (B × Pos) → Prop}

/-- A path can begin with a given candidate in at most `8ᵏ` ways. -/
theorem first_steps_le {c : Candidate (B × Pos)} (narrow : #c.cells ≤ k) :
    ∑ S ∈ c.parts, Fintype.card (S → Content) ≤ 8 ^ k :=
  calc _ ≤ ∑ _S ∈ c.parts, 4 ^ k := sum_le_sum fun S hS => by
        simpa using Nat.pow_le_pow_right (n := 4) (by norm_num) ((card_le_card (Candidate.mem_parts.1 hS).2).trans narrow)
    _ ≤ 2 ^ k * 4 ^ k := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_erase_le.trans (card_powerset c.cells ▸ Nat.pow_le_pow_right two_pos narrow))
    _ = 8 ^ k := (mul_pow ..).symm

open Classical in
/-- The test `T` recognizes the part of the path that has been chosen so far, and `U` and `x` are what is known after it. -/
theorem Fools.rest_of_path (fools : Fools μ ν k Q ε) (nonneg : 0 ≤ ε)
    (isLocal : ∀ {tag tag' c}, (∀ v ∈ c.cells, tag v = tag' v) → valid tag c → valid tag' c)
    (cs : List (Candidate (B × Pos))) (narrow : ∀ c ∈ cs, #c.cells ≤ k) (h : ℕ) {j : ℕ} {T : Table B Pos Tag → Prop}
    (test : IsTest k j T) (short : j + cs.length ≤ Q) (U : Table B Pos Tag → Finset (B × Pos))
    (x : Table B Pos Tag → B × Pos → Content)
    (cellwise : ∀ z z' v, Table.record z v = Table.record z' v → (v ∈ U z ↔ v ∈ U z') ∧ x z v = x z' v) :
    let count (z : Table B Pos Tag) : ℝ := if T z then longPaths (valid z.tag) cs h (U z) (x z) else 0
    μ.ex count ≤ ν.ex count + (1 + cs.length * 8 ^ k) ^ h * ε := by
  induction cs generalizing h j T U x with
  | nil =>
    obtain _ | h := h
    · simpa [Law.pr_eq] using fools j short T test
    · simpa using nonneg
  | cons c cs ih =>
    obtain _ | h := h
    · simpa [Law.pr_eq] using fools j (by omega) T test
    obtain ⟨few, narrow⟩ := List.forall_mem_cons.1 narrow
    have short : j + 1 + cs.length ≤ Q := by rw [List.length_cons] at short; omega
    -- The records of the cells of c say whether it survives, and which of its cells are unknown.
    let Survives (z : Table B Pos Tag) := valid z.tag c ∧ c.Agrees (U z) (x z)
    have survives {z z' : Table B Pos Tag} (same : ∀ v ∈ c.cells, z.record v = z'.record v) : Survives z = Survives z' := by
      have tags (v hv) : z.tag v = z'.tag v := congrArg (·.2.1) (same v hv)
      refine propext (and_congr ⟨isLocal tags, isLocal fun v hv => (tags v hv).symm⟩ (forall₂_congr fun v hv => ?_))
      rw [(cellwise z z' v (same v hv)).1, (cellwise z z' v (same v hv)).2]
    have unknown {z z' : Table B Pos Tag} (same : ∀ v ∈ c.cells, z.record v = z'.record v) :
        c.cells ∩ U z = c.cells ∩ U z' := by
      ext v
      simpa using fun hv => (cellwise z z' v (same v hv)).1
    have skipped := ih narrow (h + 1) (test.and (P := (¬Survives ·)) c.cells few fun z z' same => by rw [survives same])
      short U x cellwise
    have queried (S : Finset (B × Pos)) (a : S → Content) := ih narrow (h + 1 - #S)
      (test.and (P := fun z => Survives z ∧ c.cells ∩ U z = S) c.cells few fun z z' same => by
        rw [survives same, unknown same])
      short (U · \ S) (fun z => updateFinset (x z) S a) fun z z' v same => by simp [updateFinset, cellwise z z' v same]
    -- Add up the losses.
    set L : ℝ := 1 + cs.length * 8 ^ k with hL
    have one : 1 ≤ L := le_add_of_nonneg_right (by positivity)
    have losses : L ^ (h + 1) * ε + ∑ S ∈ c.parts, ∑ _a : S → Content, L ^ (h + 1 - #S) * ε ≤
        (1 + (c :: cs).length * 8 ^ k) ^ (h + 1) * ε :=
      calc _ ≤ L ^ (h + 1) * ε + ∑ S ∈ c.parts, ∑ _a : S → Content, L ^ h * ε := by
            refine add_le_add le_rfl (sum_le_sum fun S hS => sum_le_sum fun _ _ => ?_)
            have := card_pos.2 (nonempty_iff_ne_empty.2 (Candidate.mem_parts.1 hS).1)
            exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one (by omega)) nonneg
        _ = (L + (∑ S ∈ c.parts, Fintype.card (S → Content) : ℕ)) * (L ^ h * ε) := by
            simp only [sum_const, card_univ, nsmul_eq_mul, ← sum_mul, Nat.cast_sum]
            ring
        _ ≤ (L + 8 ^ k) * ((L + 8 ^ k) ^ h * ε) := by
            gcongr
            exacts [by exact_mod_cast first_steps_le few, le_add_of_nonneg_right (by positivity)]
        _ = _ := by simp only [hL, List.length_cons]; push_cast; ring
    have total := add_le_add skipped (sum_le_sum fun S (_ : S ∈ c.parts) => sum_le_sum fun a (_ : a ∈ univ) => queried S a)
    intro count
    have split (π : Law (Table B Pos Tag)) : π.ex count =
        (π.ex fun z => @ite _ (T z ∧ ¬Survives z) (propDecidable _)
          (longPaths (valid (Table.tag z)) cs (h + 1) (U z) (x z)) 0) +
        ∑ S ∈ c.parts, ∑ a : S → Content, π.ex fun z => @ite _ (T z ∧ Survives z ∧ c.cells ∩ U z = S) (propDecidable _)
          (longPaths (valid (Table.tag z)) cs (h + 1 - #S) (U z \ S) (updateFinset (x z) S a)) 0 := by
      simp only [← Law.ex_sum, ← Law.ex_add]
      refine π.ex_congr fun z => ?_
      by_cases passes : T z
      · simp only [count, passes, true_and, ite_true, longPaths_cons, Survives]
      · simp [count, passes]
    simp only [sum_add_distrib] at total
    rw [split μ, split ν]
    linarith

/-- The first half of **Lemma 12.4**: records that fool the tests have hardly more long paths. -/
theorem Fools.longPaths_le [Fintype B] [Fintype Pos] {all : List (Candidate (B × Pos))} (fools : Fools μ ν k all.length ε)
    (nonneg : 0 ≤ ε) (isLocal : ∀ {tag tag' c}, (∀ v ∈ c.cells, tag v = tag' v) → valid tag c → valid tag' c)
    (narrow : ∀ c ∈ all, #c.cells ≤ k) (h : ℕ) :
    (μ.ex fun z => Table.longPaths valid all h z) ≤
      (ν.ex fun z => Table.longPaths valid all h z) + (1 + all.length * 8 ^ k) ^ h * ε := by
  simpa only [ite_true, Table.longPaths] using fools.rest_of_path nonneg isLocal all narrow h (j := 0) .always (by simp)
    (fun z => freeCells fun b => (z b).1) Table.content fun z z' v same =>
      ⟨by simp [freeCells, show (z v.1).1 = (z' v.1).1 from congrArg (·.1) same], congrArg (·.2.2) same⟩

end CircuitBounds.Switching
