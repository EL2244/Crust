import RamSpace.GridTapes.Statement
import RamSpace.IndexTapes.FreeHeads
import RamSpace.Trials

/-!
# Remark 7.4: tapes of higher dimension

In `τ` steps no coordinate of a head exceeds `τ` in absolute value. So a position is determined by the residues of its
coordinates modulo any `q > 2τ`, and these are the digits of a short address.
-/

noncomputable section

namespace RamSpace

open Complexity Context
open RandomAccessTM (Letter)

namespace GridTM

variable (T : GridTM) (x : List Bool) (q : ℕ)

instance : Nonempty (Fin T.tapes) := ⟨T.input⟩

/-- The address of a cell. -/
def place {r : ℕ} (z : Fin r → ℤ) : ℕ := ofDigits q fun i => (z i : ZMod q).val

def control : FreeHeads.Control (Fin T.states ⊕ Bool) (Fin T.tapes) (Letter T.symbols) where
  start := .inl T.start
  next
    | .inl s, cells => (T.action s cells).next
    | .inr answer, _ => .inr answer
  write
    | .inl s, cells => (T.action s cells).write
    | .inr _, cells => cells

def motion : FreeHeads.Motion (Fin T.states ⊕ Bool) (Fin T.tapes) (Letter T.symbols) where
  init k α := (if k = T.input ∧ ∀ i : Fin T.dimension, i = T.axis ∨ α / q ^ i.val % q = 0 then x[α / q ^ T.axis.val % q]?
    else none).map .inl
  move
    | .inl s, cells, old, k =>
      ofDigits q fun i => ((old k / q ^ i.val % q : ℕ) + ((T.action s cells).move k i).offset : ZMod q).val
    | .inr _, _, old, k => old k

/-- The run with short addresses. -/
def runMod (t : ℕ) := FreeHeads.run T.control (T.motion x q) t

variable {T x q}

theorem state_run_of_le {t t' : ℕ} {answer : Bool} (h : (T.run x t).state = .inr answer) (le : t ≤ t') :
    (T.run x t').state = .inr answer := by
  induction t', le using Nat.le_induction with
  | base => exact h
  | succ t' _ ih => simp only [run, ih]

theorem natAbs_head_le (t : ℕ) (k i) : ((T.run x t).head k i).natAbs ≤ t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    simp only [run]
    split
    · omega
    · dsimp only
      generalize Step.move _ k i = m
      cases m <;> simp only [Move.offset] <;> omega

section Faithful

variable [NeZero q] {τ r : ℕ}

theorem place_lt (z : Fin r → ℤ) : place q z < q ^ r := ofDigits_lt fun _ => ZMod.val_lt _

theorem digit_place (z : Fin r → ℤ) (i : Fin r) : place q z / q ^ i.val % q = (z i : ZMod q).val :=
  ofDigits_digit (fun _ => ZMod.val_lt _) i

variable (large : 2 * τ < q)
include large

theorem val_cast {z : ℤ} (h : z.natAbs ≤ τ) : ((z : ZMod q).val : ℤ) = if 0 ≤ z then z else z + q := by
  rw [ZMod.val_intCast]
  split
  · exact Int.emod_eq_of_lt (by omega) (by omega)
  · rw [← Int.add_emod_right]
    exact Int.emod_eq_of_lt (by omega) (by omega)

theorem place_inj {z z' : Fin r → ℤ} (h : ∀ i, (z i).natAbs ≤ τ) (h' : ∀ i, (z' i).natAbs ≤ τ) :
    place q z = place q z' ↔ z = z' := by
  refine ⟨fun eq => funext fun i => ?_, congrArg _⟩
  have same := (digit_place z i).symm.trans (eq ▸ digit_place z' i)
  have := val_cast large (h i); have := val_cast large (h' i); have := h i; have := h' i
  split_ifs at * <;> omega

/-- Both runs are in the same state, and they agree on all cells near the origin. -/
theorem faithful (long : x.length ≤ τ) {t : ℕ} (le : t ≤ τ) : (T.runMod x q t).state = (T.run x t).state ∧
    (∀ k, (T.runMod x q t).head k = place q ((T.run x t).head k)) ∧
    ∀ k z, (∀ i, (z i).natAbs ≤ τ) → (T.runMod x q t).tape k (place q z) = (T.run x t).tape k z := by
  induction t with
  | zero =>
    refine ⟨rfl, fun k => by simp [runMod, FreeHeads.run, run, place, ofDigits], fun k z near => ?_⟩
    simp only [runMod, FreeHeads.run, run, motion, digit_place]
    have zero (i) : (z i : ZMod q).val = 0 ↔ z i = 0 := by
      have := val_cast large (near i); have := near i
      split_ifs at * <;> omega
    have axis := val_cast large (near T.axis)
    have := near T.axis
    simp only [zero, ← imp_iff_not_or (a := ¬ _), or_iff_not_imp_left, ne_eq]
    by_cases nonneg : 0 ≤ z T.axis
    · rw [show (z T.axis : ZMod q).val = (z T.axis).toNat by rw [ite_eq_left nonneg] at axis; omega, apply_ite (Option.map _)]
      simp only [nonneg, true_and, Option.map_none]
    · rw [List.getElem?_eq_none (by rw [ite_eq_right nonneg] at axis; omega)]
      simp [nonneg]
  | succ t ih =>
    obtain ⟨state, head, tape⟩ := ih (by omega)
    have near (k i) : ((T.run x t).head k i).natAbs ≤ τ := (natAbs_head_le t k i).trans (by omega)
    rw [show T.runMod x q (t + 1) = FreeHeads.step T.control (T.motion x q) (T.runMod x q t) from rfl, run]
    generalize T.run x t = c, T.runMod x q t = d at *
    have scanned : d.scanned = fun k => c.tape k (c.head k) := funext fun k => by
      rw [FreeHeads.Config.scanned, head, tape k _ (near k)]
    rcases now : c.state with s | answer <;>
      simp only [FreeHeads.step, state, now, scanned, control, motion, head, digit_place, true_and]
    · refine ⟨fun k => ?_, fun k z hz => ?_⟩
      · simp only [place, ZMod.natCast_zmod_val, Int.cast_add]
      · simp only [place_inj large hz (near k), tape k z hz, Function.update_apply]
    · refine ⟨fun _ => trivial, fun k z hz => ?_⟩
      simp only [place_inj large hz (near k), tape k z hz]
      exact ite_eq_right_iff.2 fun eq => eq ▸ rfl

end Faithful

/-- The steps take little space. -/
theorem computed_motion {ι : Type} {Γ : Context ι} {x : ι → List Bool} {q : ι → ℕ} [∀ a, NeZero (q a)] (T : GridTM)
    (hx : Γ.Reads x) (hq : Γ.Computes q) : FreeHeads.Motion.Computed Γ fun a => T.motion (x a) (q a) where
  init k v := by
    have digit (i : ℕ) : (Γ.ext fun _ => ℕ).Computes fun p => p.2 / q p.1 ^ i % q p.1 :=
      (Computes.var.div_pow hq.weaken (.const i)).mod hq.weaken
    have all (r) (s : (Σ _ : ι, ℕ) → Fin r → Prop) (h : ∀ i, (Γ.ext fun _ => ℕ).Decides (s · i)) :
        (Γ.ext fun _ => ℕ).Decides fun p => ∀ i, s p i := by
      induction r with
      | zero => exact (Decides.const True).congr (by simp)
      | succ r ih => exact ((h 0).and (ih _ fun i => h i.succ)).congr fun _ => Fin.forall_fin_succ
    have cell := Computes.ite ((Decides.const (k = T.input)).and <| all _ _ fun i : Fin T.dimension =>
      (Decides.const (i = T.axis)).or ((digit i).eq (.const 0))) (hx.weaken.getElem? (digit T.axis)) .none
    exact FreeHeads.computes_cases (fun o => cell.eq (.const o)) _ fun o : Option Bool => Decides.const (o.map .inl = v)
  move {_ Δ φ} old e h
    | .inr _, _, k => h k
    | .inl s, cells, k => by
      replace hq := hq.pull e
      have integer (z : ℤ) : Δ.Computes fun a => (z : ZMod (q (φ a))) := by
        obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg <;> simp only [Int.cast_neg, Int.cast_natCast] <;> space
      have digits (r) (d : _ → Fin r → ℕ) (h : ∀ i, Δ.Computes (d · i)) : Δ.Computes fun a => ofDigits (q (φ a)) (d a) := by
        induction r with
        | zero => exact .const 0
        | succ r ih => exact ((hq.mul (ih _ fun i => h i.succ)).add (h 0)).congr fun _ => ofDigits_succ ..
      exact digits _ _ fun i => (hq.zmodAdd (hq.zmodCast (((h k).div_pow hq (.const _)).mod hq)) (integer _)).zmodVal

end GridTM

open GridTM in
/-- **Remark 7.4.** The trial `L` is the run of `2 ^ L - 1` steps. -/
theorem grid_simulation : GridSimulation := by
  intro T K t long decides
  refine mem_DSPACE_of_trials long (fun b x L => (T.run x (2 ^ L - 1)).state = .inr b) ?_ ?_ ?_
  · exact fun b x L _ halted => Sum.inr_injective
      ((state_run_of_le halted (le_max_left _ (t x.length))).symm.trans (state_run_of_le (decides x) (le_max_right ..)))
  · exact fun x L enough => state_run_of_le (decides x) (by omega)
  · intro b ι Γ x L hx hL fits enough room
    have same (a) {i} (le : i ≤ 2 ^ L a - 1) := faithful (T := T) (x := x a) (q := 2 ^ (L a + 1))
      (by have := enough a; omega) (by have := enough a; omega) le
    refine (FreeHeads.decides_state T.control (b := fun a => T.dimension * (L a + 1))
      (T.computed_motion (q := fun a => 2 ^ (L a + 1)) hx (by space)) (by space) ((hL.two_pow fits).sub (.const 1))
      (fun a => by have := enough a; omega) (fun a i le k => ?_) (fun c c' => ?_) (.inr b)).congr fun a => ?_
    · exact ((same a le).2.1 k).trans_lt ((place_lt _).trans_eq (pow_mul' ..).symm)
    · exact (room (c + c' * T.dimension) (c' * T.dimension)).of_le fun a => le_of_eq (congrArg _ (by ring))
    · rw [← (same a le_rfl).1, runMod]

end RamSpace
