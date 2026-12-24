import Vrf.Qrom.Statement.Played
import Vrf.Qrom.Proof.Played.Paths
import Quantum.Proof.ReprogramTop
import Common.OracleGames.Witness.Rule
import Common.OracleGames.Proof.ReprogramTop
import Common.Tools.Mean
/-! # Reprograms -/
noncomputable section
namespace Vrf.Qrom
open Classical Common Quantum Function
open scoped ENNReal
variable {Q X S Y α β : Type} {R : Q → Type} [Fintype Y] [Nonempty Y]

theorem Reads.plain {o : Q → Bool} {f : Prog Q R β} {j} (u : Reads o o f j) : Law.Plain o f j := by
  induction f generalizing j with
  | ret b => trivial
  | draw p k ih => exact u
  | ask x k ih =>
    have := u.2; simp only [u.1, Bool.toNat_true] at this
    exact ⟨u.1, this.1, fun r => ih r (this.2 r)⟩
theorem Counted.caps {o : Q → Bool} {j q d h} {p : Prog Q R α} (c : Counted o o j q d h p) :
    ∃ B : Attacker Unit Q R α, B.Caps o j q d h ∧ Same p (B.shadow ()) :=
  let ⟨B, m, e⟩ := c; ⟨B, ⟨m.1, fun i => (m.2 i).mono (fun _ u => u.plain) le_rfl le_rfl le_rfl⟩, e⟩
/-- A lazy table's answer. -/
def readY (x : X) (T : X → Option Y) : PMF (Y × (X → Option Y)) :=
  match T x with | some y => .pure (y, T) | none => (unif Y).map fun y => (y, update T x (some y))

section One
open Reprogram
instance : ∀ c : Call X S, Nonempty (Call.Reply Y c)
  | .ask _ => ‹_› | .set p => ⟨p.support_nonempty.some⟩
def hostOne (new : Bool) : (c : Call X S) → (X → Option Y) × ℝ≥0∞ → PMF (Call.Reply Y c × (X → Option Y) × ℝ≥0∞)
  | .ask x, u => (readY x u.1).map fun r => (r.1, r.2, u.2)
  | .set p, u => p.bind fun z => (unif Y).map fun y =>
      (z, if new then update u.1 z.1 (some y) else u.1, u.2 + ⨆ x, p.map Prod.fst x)
theorem law_one (new : Bool) (D : Player X S Y α) (T c) : law new D T = (lawWith (hostOne new) D (T, c)).map Prod.fst := by
  induction D generalizing T c with
  | ret a => rw [lawWith, PMF.pure_map]; rfl
  | draw p k ih => exact (congrArg _ (funext fun b => ih b T c)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    rw [lawWith, PMF.map_bind]
    rcases x with x | p
    · rw [Reprogram.law]
      cases u : T x <;> simp only [hostOne, readY, u, PMF.pure_map, PMF.pure_bind, PMF.bind_map]
      · exact congrArg _ (funext fun y => ih ..)
      · exact ih ..
    · simp only [Reprogram.law, hostOne, PMF.bind_bind, PMF.bind_map]
      exact congrArg _ (funext fun z => congrArg _ (funext fun y => ih ..))
theorem masses_one (D : Player X S Y α) (T c) :
    Common.mean (lawWith (hostOne false) D (T, c)) (·.2.2) = c + masses D T := by
  have add {γ : Type} (l : PMF γ) (c : ℝ≥0∞) (f : γ → ℝ≥0∞) : Common.mean l (fun b => c + f b) = c + ∑' b, l b * f b := by
    rw [Common.mean_add, Common.mean_const]; rfl
  induction D generalizing T c with
  | ret a => exact (mean_pure ..).trans (add_zero _).symm
  | draw p k ih => rw [lawWith, Common.mean_bind, funext fun b => ih b T c]; exact add ..
  | ask x k ih =>
    rw [lawWith, Common.mean_bind]
    rcases x with x | p
    · rw [masses]
      cases u : T x <;> simp only [hostOne, readY, u, PMF.pure_map, mean_pure, Common.mean_map, ih]
      exact add ..
    · simp only [masses, hostOne, Common.mean_bind, Common.mean_map, ih, Bool.false_eq_true, if_false, Common.mean_const]
      rw [add, add_assoc]
end One

section Many
open ReprogramMany
instance : ∀ c : Call X S, Nonempty (Call.Reply Y c)
  | .ask _ => ‹_› | .set p => ⟨p.support_nonempty.some⟩
def hostMany (new : Bool) : (c : Call X S) → (X → Option Y) → PMF (Call.Reply Y c × (X → Option Y))
  | .ask x, T => readY x T
  | .set p, T => p.map fun z => (z, fun x => if new ∧ x ∈ z.1 then none else T x)
theorem law_many (new : Bool) (D : Player X S Y α) (T) : law new D T = (lawWith (hostMany new) D T).map Prod.fst := by
  induction D generalizing T with
  | ret a => rw [lawWith, PMF.pure_map]; rfl
  | draw p k ih => exact (congrArg _ (funext fun b => ih b T)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    rw [lawWith, PMF.map_bind]
    rcases x with x | p
    · rw [ReprogramMany.law]
      cases u : T x <;> simp only [hostMany, readY, u, PMF.pure_bind, PMF.bind_map]
      · exact congrArg _ (funext fun y => ih ..)
      · exact ih ..
    · simp only [ReprogramMany.law, hostMany, PMF.bind_map]
      exact congrArg _ (funext fun z => ih ..)
omit [Fintype Y] in
theorem sets_same {ε : ℝ≥0∞} {D D' : Player X S Y α} (e : Same D D') {m} (u : Sets ε D m) : Sets ε D' m := by
  refine Check.same (step := fun | .ask _, m, F => ∀ y, F y m | .set p, m, F => 0 < m ∧
    (∀ x, (p.map fun z => x ∈ z.1) True ≤ ε) ∧ ∀ z ∈ p.support, F z (m - 1)) ⟨fun _ _ => trivial, fun _ _ _ _ => .rfl, ?_, ?_, ?_⟩ e u
  · rintro (_ | _) _ _ <;> rfl
  · rintro (_ | _) _ _ _ i v
    · exact fun y => i _ _ (v y)
    · exact ⟨v.1, v.2.1, fun z hz => i _ _ (v.2.2 z hz)⟩
  · rintro (_ | _) _ _ _ _ v
    · exact fun y i => v i y
    · exact ⟨(v (Classical.arbitrary _)).1, (v (Classical.arbitrary _)).2.1, fun z hz i => (v i).2.2 z hz⟩
end Many

theorem reprograms : Reprograms := by
  intro X S Y _ _ j q d h m s
  refine ⟨fun D c u => ?_, fun D ε hε c u b => ?_⟩ <;> obtain ⟨B, c, e⟩ := c.caps
  · have one (P : ℝ) (hP : 0 ≤ P) (v : Reprogram.masses D (fun _ => none) ≤ .ofReal P) :
        Reprogram.gap D ≤ min (√(m * s * P) + s * P / 2) (√(s * P) + 2 * s * P) := by
      have := reprogramRule _ _ B _ j q d h c 1 0 m P hP X S Y (Common.through _)
        (fits_through (fun _ w => w) (by convert calls_none _ using 2; rename_i x; cases x <;> rfl))
      rw [run_through] at this
      have := this (calls_same e u) (by
        rw [← zero_add (Reprogram.masses _ _), ← masses_one, ← e, masses_one, zero_add]; exact v)
      simp only [Reprogram.gap, Reprogram.chance, fun b => law_one (α := Bool) (X := X) (S := S) (Y := Y) b (c := 0), e _] at this ⊢
      simpa [s] using this
    refine ⟨one, fun ε hε v => (one (m * ε) (by positivity) ((Reprogram.massesLe _ _ _ _ D _ m _ v).trans_eq ?_)).trans_eq ?_⟩
    · rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    · rw [show m * s * (m * ε) = m ^ 2 * (s * ε) by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
      simp only [mul_assoc]
  · have := reprogramManyRule _ _ B _ j q d h c 1 0 m ε hε X S Y (Common.through _)
      (fits_through (fun _ w => w) (by convert calls_none _ using 2; rename_i x; cases x <;> rfl))
    rw [run_through] at this
    have := this (sets_same e u)
    simp only [ReprogramMany.chance, law_many, e _] at this ⊢
    cases b
    · simpa [s] using this.1
    · simpa [s] using this.2
end Vrf.Qrom
