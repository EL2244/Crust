import WalkingOut.Oracle.Eve.Coupling.Apart
import WalkingOut.Oracle.Eve.Ideal.Intersections
import WalkingOut.Oracle.Eve.Ideal.Repeats

/-!
# Calm experiments (Section 10.5, steps 2 and 3)

The experiment is *calm* if it makes no intersection query and never creates a label that was seen before. This is
likely. In a calm experiment the entries of the two parties stay apart, so that one configuration can hold them all.
-/

noncomputable section
namespace WalkingOut.Oracle.Ideal
open scoped Finset
variable {W : Forest} {Cn M : Type} {s : View W Cn M} {ω : Bool → Cn × W.Config} {x : W.Config} {R : W.Cell → Prop}
  {e γ j n B N : ℕ} {σ δ : ℝ}

/-- The entries of the two parties are apart, when Eve's view is `s` and their randomness is `ω`. -/
def BothApart (s : View W Cn M) (ω : Bool → Cn × W.Config) : Prop :=
  TapesApart s.table (fun S => (ω S).2) fun S => s.notes S (ω S)

/-- The configuration `x` merges the entries of the two parties. -/
def BothMerge (x : W.Config) (R : W.Cell → Prop) (γ : ℕ) (s : View W Cn M) (ω : Bool → Cn × W.Config) : Prop :=
  ∀ S, Merges s.table.U s.table.Z x R γ (ω S).2 (ω (!S)).2 (s.notes S (ω S)) (s.notes (!S) (ω (!S)))

namespace Attack
variable [Finite Cn] [Nonempty Cn] (T : Attack W Cn M)

/-- Every query of step `j` of epoch `e` is safe. -/
def SafeAt (s : View W Cn M) (e j : ℕ) (ω : Bool → Cn × W.Config) : Prop :=
  ∀ q ∈ T.queries s e j (ω (T.speaker e)),
    Safe s.table (ω (T.speaker e)).2 (ω (!T.speaker e)).2 (s.notes (!T.speaker e) (ω (!T.speaker e))) q

/-- Every step of the experiment is safe. -/
def Calm (ω : Bool → Cn × W.Config) : Prop := ∀ e < T.count, ∀ j ≤ T.probes e, T.SafeAt (T.view ω e j) e j ω

/-- The configuration `x` merges the entries that the parties have at the end. -/
def MergesInto (x : W.Config) (R : W.Cell → Prop) (γ : ℕ) (ω : Bool → Cn × W.Config) : Prop :=
  ∀ S, Merges T.U T.start.table.Z x R γ (ω S).2 (ω (!S)).2 (T.finalNotes ω S) (T.finalNotes ω (!S))

/-- **Steps (2) and (3).** The experiment is calm, except for an intersection query or a repeated label. -/
theorem pr_not_calm_le (sparse : W.Sparse B σ) (pos : 1 ≤ B) (few : T.AtMost n) (thorough : T.Thorough n δ)
    (total : T.totalQueries n ≤ N) :
    ((unif _).pr fun ω => ¬T.Calm ω) ≤ 2 * T.count * δ + N * ((4 * N + 2 * #T.U) * σ) := by
  refine (Law.pr_le_add _ fun ω => not_imp_comm.1 fun neither e epoch j step q asked => ?_).trans
    (add_le_add (intersections_are_rare few thorough) (clashes_are_rare sparse pos few total))
  exact ⟨fun intersects => neither (.inl ⟨e, epoch, j, step, q, asked, intersects⟩),
    fun clash => neither (.inr ⟨e, epoch, j, step, q, asked, clash⟩)⟩

variable {T}

/-! ## One safe step -/

/-- A safe step keeps the entries apart. -/
theorem SafeAt.apart (safe : T.SafeAt s e j ω) (apart : BothApart s ω) : BothApart (T.next s e j ω) ω := by
  have after := ((apart (T.speaker e)).idealRun safe).table (b' := (T.next s e j ω).table)
    (Table.publish_U ..) (Table.publish_Z ..)
  exact (Bool.forall_bool' (T.speaker e)).2 ⟨by simpa [idealStep] using after, by simpa [idealStep] using after.symm⟩

theorem merges_idealStep (merges : BothMerge x R γ (T.next s e j ω) ω) :
    Merges s.table.U s.table.Z x R γ (ω (T.speaker e)).2 (ω (!T.speaker e)).2 (T.idealStep s e j (ω (T.speaker e))).2
      (s.notes (!T.speaker e) (ω (!T.speaker e))) := by
  simpa [observe] using merges (T.speaker e)

/-- A configuration that merges the entries after a safe step merged them before it. -/
theorem SafeAt.merged_before (safe : T.SafeAt s e j ω) (merges : BothMerge x R γ (T.next s e j ω) ω) :
    BothMerge x R γ s ω :=
  have before := (merges_idealStep merges).back_idealRun safe
  (Bool.forall_bool' (T.speaker e)).2 ⟨before, by simpa using before.symm⟩

/-! ## All the steps -/

/-- What every safe step preserves holds at the end of a calm experiment. -/
theorem Calm.at_end (calm : T.Calm ω) (P : ℕ → ℕ → Prop) (start : P 0 0)
    (epoch : ∀ e, P e (T.probes e + 1) → P (e + 1) 0)
    (step : ∀ e < T.count, ∀ j, T.SafeAt (T.view ω e j) e j ω → P e j → P e (j + 1)) : P T.count 0 := by
  have within {e} (lt : e < T.count) (first : P e 0) (j : ℕ) (le : j ≤ T.probes e + 1) : P e j := by
    induction j with
    | zero => exact first
    | succ j ih => exact step e lt j (calm e lt j (by omega)) (ih (by omega))
  suffices ∀ e ≤ T.count, P e 0 from this _ le_rfl
  intro e le
  induction e with
  | zero => exact start
  | succ e ih => exact epoch e (within le (ih (by omega)) _ le_rfl)

/-- At the end of a calm experiment, the entries of the two parties are distinct nodes with distinct labels. -/
theorem Calm.apart (calm : T.Calm ω) : TapesApart T.start.table (fun S => (ω S).2) (T.finalNotes ω) :=
  have apart : BothApart (T.finalView ω) ω := calm.at_end (fun e j => BothApart (T.view ω e j) ω)
    (T.view_start ω ▸ fun _ => .of_empty) (fun e ih => T.view_epoch e ω ▸ ih)
    fun e _ j safe ih => T.view_step e j ω ▸ safe.apart ih
  fun S => (apart S).table view_U.symm view_Z.symm

end Attack
end WalkingOut.Oracle.Ideal
