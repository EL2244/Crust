import SizeDepth.Speedup.Tapes
import Shared.Complexity.PolyTime.Binary.Int

/-! # The speedup for Turing machines -/

noncomputable section

namespace SizeDepth

open Complexity TuringMachine

variable {Ω : Type} {e : Ω → Tree} {M : TuringMachine} {x y : Ω → List Bool} {t H d i n : Ω → ℕ}

namespace Tapes

/-- A function on a fixed finite type is a table. -/
theorem ptime_table {β γ : Type} [Coded β] [Coded γ] [Finite β] (f : β → γ) {b : Ω → β} (h : PTime e b) :
    PTime e fun ω => f (b ω) :=
  (PTime.of_finite (e := e) f).pull (fun ω => ⟨ω, b ω⟩) h.ptree_ext

theorem ptime_ofNumber {ρ : Type} [Finite ρ] [Nonempty ρ] [Coded ρ] (h : BTime e n) :
    PTime e fun ω => (ofNumber (n ω) : ρ) :=
  ptime_table (Finite.equivFin ρ).symm (.finMk (.modBinary h (.const _) fun _ => Nat.card_pos))

/-- The new registers are found by a table and a little arithmetic. -/
theorem btime_next {seen : Ω → Register (TapeOf M) ⊕ TapeOf M → ℕ} (hn : BTime e fun ω => (x ω).length)
    (h : ∀ q, BTime e fun ω => seen ω q) (r : Register (TapeOf M)) :
    BTime e fun ω => (computation M (x ω)).next (seen ω) r := by
  have table {R : Type} [Coded (Binary R)] (f : View M → R) : BTime e fun ω => f (decode (seen ω)) :=
    ptime_table (fun v => Binary.mk (f v))
      ((ptime_ofNumber (h _)).pair ((ptime_ofNumber (h _)).pair (.pi_const fun j => ptime_ofNumber (h _))))
  obtain _ | (_ | _ | j) | j | j := r
  · exact table fun v => number (action v).next
  · exact ((BTime.natCastInt (h _)).addInt (table fun v => (action v).inputMove.offset)).toNat.minNat (hn.addNat (.const 1))
  · exact (h _).addNat (table fun v => (action v).print.toList.length)
  · have move {a : Ω → ℕ} {m : Ω → ℤ} (ha : BTime e a) (hm : BTime e m) :
        BTime e fun ω => Equiv.intEquivNat (Equiv.intEquivNat.symm (a ω) + m ω) := by
      have cell : BTime e fun ω => Equiv.intEquivNat.symm (a ω) := by simp only [intEquivNat_symm_apply]; polytime
      simp only [intEquivNat_apply]
      polytime
    exact move (h _) (table fun v => ((action v).move j).offset)
  · exact h _
  · exact table fun v => number (written v j)

/-- A cell of the input tape is blank or holds one bit of the input. -/
theorem checkable_input (hn : BTime e fun ω => (x ω).length) :
    CheckableSeq e (fun ω a => number (inputCell (x ω) a)) Empty (fun ω => bitAt (x ω)) d fun _ => 0 := by
  have cell (x : List Bool) (a : ℕ) : inputCell x a = if 0 < a ∧ a ≤ x.length then some (bitAt x ⟨a - 1⟩) else none := by
    cases a <;> grind [inputCell, bitAt]
  refine Definable.congr (P := fun p => ∃ b : Bool, (bitAt (x p.1.1) ⟨p.1.2.val - 1⟩ = true ↔ b = true) ∧
      (if 0 < p.1.2.val ∧ p.1.2.val ≤ (x p.1.1).length then number (some b) else number (none : Option Bool)) = p.2.val)
    (.exists_finite fun b => .and (.iff (.lookup (by polytime)) (.of_pdec (.const _))) (.of_pdec (by polytime)))
    fun p => ?_
  simp only [← Bool.eq_iff_iff, exists_eq_left', cell, apply_ite number]

theorem isShallow (M : TuringMachine) (hn : BTime e fun ω => (x ω).length) :
    Computation.IsShallow e (fun ω => computation M (x ω)) (fun ω => bitAt (x ω)) d where
  start r := (Checkable.of_btime (.const ((computation M []).register r 0))).congr fun _ => by cases r <;> rfl
  init
    | .input => checkable_input hn
    | .output | .work _ => Checkable.of_btime (.const (number (none : Option Bool)))
  next r := .of_btime (btime_next (x := fun p : Σ _ : Ω, _ => x p.1) hn.weaken (fun q => by polytime) r)

end Tapes

/-- **A Turing machine as a formula.** If a machine turns `x` into `y` in fewer than `H⁴` steps, and `d ≥ log H`, then each
entry of `y` is found from `x` by uniform formulas in which a path passes `O(H d²)` nodes and sums over `O(H³ d³)` bits. -/
theorem definable_output {Ω : Type} {e : Ω → Tree} {M : TuringMachine} {x y : Ω → List Bool} {t H d i : Ω → ℕ}
    {o : Ω → Option Bool} (run : ∀ ω, M.Outputs (x ω) (y ω) (t ω)) (lt : ∀ ω, t ω < H ω ^ 4) (log : ∀ ω, H ω ≤ 2 ^ d ω)
    (hn : BTime e fun ω => (x ω).length) (hH : BTime e H) (hd : PTime e d) (hi : BTime e i) (ho : PTime e o) :
    Definable e (fun ω => (y ω)[i ω]? = o ω) SumVariable (fun ω => bitAt (x ω)) (fun ω => H ω * (d ω + 1) ^ 2)
      fun ω => H ω ^ 3 * (d ω + 1) ^ 3 := by
  have pos (ω) : 0 < H ω := Nat.pos_of_ne_zero fun zero => by simpa [zero] using lt ω
  have time := (HasBits.of_le_two_pow log).pow 4
  -- Words of `c (d + 1)` bits are long enough.
  obtain ⟨b, seen⟩ := Tapes.exists_seen_le M
  obtain ⟨c, fits⟩ := ((HasBits.const 2).mul time).add (.const b)
  have wider (ω) : c * (d ω + 1) + 1 ≤ (c + 1) * (d ω + 1) := by rw [Nat.add_mul]; omega
  have registers (r) : CheckableSeq e (fun ω => upTo (H ω ^ 4) ((Tapes.computation M (x ω)).register r)) SumVariable
      (fun ω => bitAt (x ω)) (fun ω => H ω * (d ω + 1) ^ 2) fun ω => H ω ^ 3 * (d ω + 1) ^ 3 := by
    refine Definable.mono ((Tapes.isShallow M hn).speedup (d := fun ω => c * (d ω + 1)) hH (by polytime) pos
      (fun ω => le_trans ?_ (fits ω)) (fun ω q k _ => (seen ..).trans_lt (lt_of_lt_of_le ?_ (fits ω))) r)
      ⟨(c + 1) ^ 2, fun ⟨⟨ω, _⟩, _⟩ => le_add_right ?_⟩ ⟨(c + 1) ^ 3, fun ⟨⟨ω, _⟩, _⟩ => ?_⟩ <;> dsimp only
    · have := Nat.le_self_pow (n := 4) (by omega) (H ω)
      omega
    · omega
    all_goals
      rw [Nat.mul_left_comm, ← Nat.mul_pow (c + 1)]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (wider ω) _)
  -- The result is the last content of the output tape.
  have output := Computation.checkable_memory (j := .output) (k := fun ω => H ω ^ 4 - 1)
    (Checkable.of_btime (.const (number (none : Option Bool)))) registers (by polytime)
    ((time.of_le fun _ => Nat.sub_le ..).mono fun ω => le_mul_succ_sq (pos ω)) fun ω => Nat.sub_one_lt_of_lt (lt ω)
  refine (output.eq (φ := fun ω => ω) (a := fun ω => number (o ω)) .self hi
    (Tapes.ptime_table (fun o => Binary.mk (number o)) ho)).congr fun ω => ?_
  rw [← ((run ω).mono (Nat.le_sub_one_of_lt (lt ω))).2]
  exact number_inj.symm

end SizeDepth
