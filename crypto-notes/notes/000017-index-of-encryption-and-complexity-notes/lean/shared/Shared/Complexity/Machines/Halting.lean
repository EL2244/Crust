import Shared.Complexity.PolyTime.Bridge

/-! A machine that halts does so before it repeats a configuration, so its time is at most exponential in its space. -/

noncomputable section

namespace Complexity

namespace TuringMachine

variable {M : TuringMachine} {x y : List Bool} {s t : ℕ}

/-- The configuration without its output. -/
def Config.silent (c : M.Config) : M.Config := { c with output := [] }

theorem silent_step (c : M.Config) : (M.step x c).silent = (M.step x c.silent).silent := by
  obtain ⟨_ | q, _, _, _, _⟩ := c <;> rfl

theorem card_window_le (M : TuringMachine) : ∃ c, ∀ n s, Fintype.card (M.Window n s) ≤ (n + 2) * 2 ^ (c * (s + 1)) := by
  refine ⟨M.states + 6 * M.tapes, fun n s => ?_⟩
  have h₁ : M.states + 1 ≤ 2 ^ M.states := Nat.lt_two_pow_self
  have h₂ : (2 + 1) ^ (2 * s + 1) ≤ (2 ^ 2) ^ (2 * s + 1) := Nat.pow_le_pow_left (by decide) _
  have h₃ : 2 * s + 1 ≤ 2 ^ (2 * s + 1) := Nat.lt_two_pow_self.le
  simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  calc _ ≤ 2 ^ M.states * ((n + 2) * (((2 ^ 2) ^ (2 * s + 1)) ^ M.tapes * (2 ^ (2 * s + 1)) ^ M.tapes)) :=
        Nat.mul_le_mul h₁ (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left h₂ _) (Nat.pow_le_pow_left h₃ _)))
    _ = (n + 2) * 2 ^ (M.states + (2 * (2 * s + 1) * M.tapes + (2 * s + 1) * M.tapes)) := by
        rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, mul_left_comm, ← pow_add, mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (Nat.le.intro (k := M.states * s + 3 * M.tapes) (by ring)))

theorem Outputs.of_usesSpace (h : M.Outputs x y t) (space : M.UsesSpace x s) :
    M.Outputs x y (Fintype.card (M.Window x.length s)) := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases le_or_gt t (Fintype.card (M.Window x.length s)) with le | lt
    · exact h.mono le
    have short (i j : ℕ) (ij : i < j) (jt : j ≤ t)
        (same : ((M.run x i).snapshot x.length s t).1 = ((M.run x j).snapshot x.length s t).1) :
        M.Outputs x y (Fintype.card (M.Window x.length s)) := by
      have back (u) (hu : u ≤ t) : (M.run x u).silent =
          Snapshot.config (o := 0) (((M.run x u).snapshot x.length s t).1, ⟨[], le_rfl⟩) :=
        (congrArg Config.silent (config_snapshot_run (fun v _ => space v) ((M.length_output_le x u).trans hu))).symm
      have later (d : ℕ) : (M.run x (i + d)).silent = (M.run x (j + d)).silent := by
        induction d with
        | zero => exact (back i (by omega)).trans (same ▸ (back j jt).symm)
        | succ d ih => rw [← Nat.add_assoc, ← Nat.add_assoc, run_succ, run_succ, silent_step, ih, ← silent_step]
      have halted : (M.run x (i + (t - j))).state = none :=
        (congrArg Config.state (later (t - j))).trans (by rw [Nat.add_sub_cancel' jt]; exact h.1)
      exact ih (i + (t - j)) (by omega) ⟨halted, Outputs.unique ⟨halted, rfl⟩ h⟩
    by_contra no
    refine absurd (Fintype.card_le_of_injective (fun i : Fin t => ((M.run x i).snapshot x.length s t).1) fun i j same => ?_)
      (by rw [Fintype.card_fin]; exact not_le.2 lt)
    rcases lt_trichotomy i.val j.val with ij | eq | ji
    exacts [absurd (short i j ij j.2.le same) no, Fin.ext eq, absurd (short j i ji i.2.le same.symm) no]

/-- A halting run in space `s` takes at most `(n + 2) · 2 ^ O(s)` steps. -/
theorem exists_time_of_space (M : TuringMachine) : ∃ c, ∀ x y t s, M.Outputs x y t → M.UsesSpace x s →
    M.Outputs x y ((x.length + 2) * 2 ^ (c * (s + 1))) :=
  let ⟨c, hc⟩ := M.card_window_le
  ⟨c, fun _ _ _ _ h space => (h.of_usesSpace space).mono (hc ..)⟩

end TuringMachine

theorem exists_dtime_of_dspace {S : ℕ → ℕ} {L : Lang} (h : L ∈ DSPACE S) :
    ∃ c, L ∈ DTIME fun n => (n + 2) * 2 ^ (c * S n) := by
  obtain ⟨M, k, h⟩ := h
  obtain ⟨c, hc⟩ := M.exists_time_of_space
  refine ⟨c * k, M, 2 ^ (c * (k + 1)), fun x => ?_⟩
  obtain ⟨⟨t, out⟩, space⟩ := h x
  refine (hc _ _ _ _ out space).mono (le_trans (le_of_eq ?_) (Nat.le_add_right ..))
  rw [show c * (k * S x.length + k + 1) = c * (k + 1) + c * k * S x.length by ring, pow_add, mul_left_comm]

theorem LOGSPACE_subset_P : LOGSPACE ⊆ P := fun L h => by
  classical
  obtain ⟨k, M, c, h⟩ := exists_dtime_of_dspace h
  have len : PBound (enc : List Bool → Tree) fun x => x.length := PTime.self.length.pbound
  have out : PTime enc fun x => [decide (x ∈ L)] := TuringMachine.ptime_of_outputs .self
    (((PBound.const c).mul ((len.add (.const 2)).mul (len.two_pow_of_le_log k fun _ => le_rfl))).add (.const c)) h
  exact mem_P_iff.2 (PDec.polyDecidable ((PDec.eq out (.const [true])).congr fun x => by simp))

end Complexity
