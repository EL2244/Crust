import Vrf.Vole.Sound.Witness.Real
import Vrf.Vole.Rounds.Main
import Vrf.Vole.Statement.Sharp
/-! # Pins: what the verifier refuses, what the extractor reads, and the terms of the bounds -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Shape Fintype

section Any
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z St W K : Type} {V : Z → Type} (O : Ops R Z V) (F : Faker O)
  (U : Outer R St W K) (once : Prop) (t : ℕ)
/-- An accepted proof carries its statement, opens to a first message, has a nonzero challenge, and the challenge is the
answer at the last digest. -/
theorem pin_verify (g s π) : val g ((O.system F U once t).verify s π) = true ↔ U.fits s π.later.m1 ∧
    let σ := val g (O.salt (U.st s) π.sent)
    ∃ f q, val g (O.recover σ π) = some (f, q) ∧ π.later.c ≠ 0 ∧
      val g (O.C.last (O.C.h₃ g (U.st s) σ f q π.later) π.later.ctr) = some π.later.c := by
  simp only [Ops.system, val_ite, Ops.verify, val_bind]
  by_cases h : U.fits s π.later.m1
  · rcases e : val g (O.recover (val g (O.salt (U.st s) π.sent)) π) with _ | ⟨f, q⟩
    · simp [h]
    · simp only [h, if_true, true_and, (replays _ _ _ _ _ _ O.C g _ _ f q π.later).2]
      exact ⟨fun k => ⟨f, q, rfl, k⟩, fun ⟨_, _, e, k⟩ => by cases e; exact k⟩
  · simp [h]
/-- The extractor returns witnesses only. -/
theorem pin_extract (L s π w) (h : (O.system F U once t).extract L s π = some w) : U.rel s w := by
  simpa using List.find?_some h
/-- It does not search: where the list holds no seed for some leaf of each group, it returns nothing. -/
theorem pin_reads (L s π) (h : ∀ σ i, ∃ j, ∀ c, F.seed L σ i j c = none) : (O.system F U once t).extract L s π = none := by
  have : ∀ σ f i, O.candidate F L σ f i = none := fun σ f i => dif_neg fun k => by
    obtain ⟨j, e⟩ := h σ i
    simpa [e] using k j
  have : O.candidates F L (U.st s) π = [] := by
    unfold Ops.candidates
    dsimp only
    cases val _ (O.recover _ π) <;> simp [this]
  simp [Ops.system, this]
/-- With fixed messages a statement is new exactly if it was not simulated. -/
theorem pin_same (a s s') : (O.system F (Outer.fixed R a) once t).same s s' ↔ s = s' := ⟨fun h => h.elim id (·.1), .inl⟩
/-- Two statements that the hashes do not tell apart are the same if one answer carries both, or if the prover runs once. -/
theorem pin_same_late (s s') : (O.system F U once t).same s s' ↔
    s = s' ∨ U.st s = U.st s' ∧ (once ∨ ∃ a, U.fits s a ∧ U.fits s' a) := .rfl
/-- The statement is the answer to the first challenge, and the hashes before it cover the fixed x alone. -/
def Outer.late (R : Rel S.K S.Wit S.Pad) (x : R.St) (m : R.M0) : Outer R R.Msg (Bits S.Wit) (Bits S.Label) :=
  ⟨fun _ => x, fun s => R.Holds (x, m, fun _ _ => s), fun s w => pure (w, m, fun _ _ => s), fun s => pure (m, fun _ _ => s),
    S.cut, some, fun _ _ _ _ _ w => some w, Eq⟩
/-- With fresh coins such statements stay apart. With derived coins they are all the same, so that one simulated proof
leaves no statement new. -/
theorem pin_late (x m s s') : (Outer.late R x m).Carries ∧ ((O.system F (Outer.late R x m) False t).same s s' ↔ s = s') ∧
    (O.system F (Outer.late R x m) True t).same s s' :=
  ⟨⟨fun _ _ _ h _ _ => by cases (PMF.mem_support_pure_iff ..).1 h; rfl, fun _ _ h _ _ => by cases (PMF.mem_support_pure_iff ..).1 h; rfl⟩,
    ⟨fun h => h.elim id fun h => h.2.elim False.elim fun ⟨_, a, b⟩ => a.trans b.symm, .inl⟩, .inr ⟨rfl, .inl trivial⟩⟩
end Any
/-- The bounds of Theorems 1 and 2, and the calls that pay for lucky challenges, written out. -/
theorem pin_bounds (N : ℝ) : boundTwo N = 103 * N / (100 * 2 ^ 128) + 7 * N ^ 2 / 2 ^ 256 ∧
    boundOne 121 9 9 N = 9 * N / 2 ^ 130 + 7 * N ^ 2 / 2 ^ 256 := by
  constructor
  · rw [boundTwo]; ring
  · rw [boundOne, max_eq_right (a := (2 : ℝ) ^ (-128 : ℤ)) (by norm_num), max_eq_right (by norm_num)]; push_cast; ring
theorem pin_nc {K W P : Type} (R : Rel K W P) (q n m : ℕ) : nc R q n m = q + (2 * R.more + 4) * n + (2 * R.more + 6) * m ∧
    nc (Real.lean 136).R q n m = q + 4 * n + 6 * m ∧ nv (Real.lean 136).S (Real.lean 136).R = 213632 :=
  ⟨by rw [nc]; ring, by rw [nc, show (Real.lean 136).R.more = 0 from rfl]; push_cast; ring, Real.lean_nv _⟩
/-- From an empty list of queries the extractors get nothing. -/
theorem pin_empty_lean (F : LeanForm) {St W K} (U : Outer (S := F.S) F.R St W K) (s π) : (F.system U).extract [] s π = none :=
  pin_reads _ _ _ _ _ _ _ _ fun _ _ => ⟨0, fun _ => rfl⟩
theorem pin_empty_whole (F : Whole) {St W K} (U : Outer (S := F.S) F.R St W K) (s π) : (F.system U).extract [] s π = none :=
  pin_reads _ _ _ _ _ _ _ _ fun _ _ => ⟨0, fun _ => rfl⟩
/-- Each of the four shares is in the round error, and one of them is the round error. -/
theorem pin_roundErr (S : Shape) (z : Sizes) (n ε e : ℝ) : roundErr S z n ε ≤ e ↔ n ^ 3 / 6 / card S.K ^ S.ln ≤ e ∧ ε ≤ e ∧
    1 / card S.K ≤ e ∧ (max 2 (S.dm + 1) : ℕ) / card S.Chal * (z.num / z.den : ℝ) ≤ e := by simp [roundErr, and_assoc]
/-- A salt of one value leaves no room, and a bare salt none at all. -/
theorem pin_room {St Sent Salt : Type} [Fintype Salt] (e) (M : ℝ) :
    ((Salting.hashed : Salting St Sent Unit).Room M ↔ M ≤ 1) ∧ ¬ (Salting.bare e : Salting St Sent Salt).Room M := by
  simp [Salting.Room]
instance : Nonempty LeanForm := ⟨Real.lean 136⟩
instance : Nonempty Whole := ⟨Real.whole⟩
instance : Nonempty Form := ⟨Real.whole.toForm⟩
end Vrf.Vole
