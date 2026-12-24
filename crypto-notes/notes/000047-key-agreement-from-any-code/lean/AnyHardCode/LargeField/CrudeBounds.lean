import AnyHardCode.LargeField.Shapes
import AnyHardCode.LargeField.Sizes
import AnyHardCode.Protocol.Cancellation
import AnyHardCode.Statements

/-! # The exponents 8 and 41

With `ν = np`, the parties make `Õ(ν^10)` runs side by side, each with `Õ(ν^4)` rounds and `Õ(ν^26)` bits. So the bounds of the
introduction hold with room to spare. -/

noncomputable section
namespace AnyHardCode.LargeField
open Complexity Derivation LinearCode

/-! ## The length of the data, with numbers in unary -/

theorem width_scalar (s : Shape) : width (ZMod s.p) ≤ 2 * s.p := width_le fun c => (Length.fin ⟨c.val, c.val_lt⟩).le

theorem width_point (s : Shape) : width (Point (ZMod s.p) s.n) ≤ 2 * (s.n * s.p) := width_le fun α => by
  have : codeLength α.2 ≤ 2 * s.p := (codeLength_le_width α.2.val).trans (width_scalar s)
  nlinarith [Length.pair α.1 α.2, Length.fin α.1, s.two_le_n, s.three_le_p]

theorem width_marked (s : Shape) : width (Marked (ZMod s.p) s.n) ≤ 3 * (s.n * s.p) ^ 2 := width_le fun y => by
  have scalar (c : ZMod s.p) := (codeLength_le_width c).trans (width_scalar s)
  have number : ∀ o : Option (Fin s.n), codeLength o ≤ 2 * s.n + 1
    | none => le_add_self
    | some i => (Length.pair i ()).trans_le (Nat.succ_le_succ (Length.fin i))
  show codeLength (y.code, y.number, y.point) ≤ _
  grw [Length.pair, Length.pair, Length.table fun i => add_le_add (Length.fin i).le (number (y.number i)),
    Length.table fun i => add_le_add (Length.fin i).le (scalar (y.point i)), codeLength_eq,
    Submodule.size_enc_le fun c => (codeLength_eq c).ge.trans (scalar c)]
  rw [Nat.card_fin]
  nlinarith [Nat.mul_le_mul_left s.n s.three_le_p, s.two_le_n]

/-! ## One run, and all runs -/

/-- The logarithm of `ν`. -/
def scale (x : Σ s : Shape, s.Code) : ℕ := Nat.log 2 (x.1.n * x.1.p)

theorem soft_points : Soft scale (fun x => x.1.n * x.1.p) scale :=
  ((Soft.two_pow (k := scale)).mul (.const 2)).of_le fun _ => (Nat.lt_pow_succ_log_self one_lt_two _).le

theorem soft_length : Soft scale (fun x => x.1.n) scale := soft_points.of_le fun _ => Nat.le_mul_of_pos_right _ (NeZero.pos _)

/-- The staircase of a code over a prime field larger than its length. -/
abbrev staircaseOf (x : Σ s : Shape, s.Code) : stair (ofGenerator x.2) 0 0 ⊢ .clear (ZMod x.1.p) :=
  staircase x.1.length_lt_char x.1.scalars_lt_char (ofGenerator x.2)

theorem staircaseOf_sizes : Line.Within scale (fun x => stair (ofGenerator x.2) 0 0) (fun x => 7 * scale x) ∧
    Within scale staircaseOf .rounds (fun x => 4 * scale x) ∧ Within scale staircaseOf .bits fun x => 22 * scale x :=
  have prime : Soft scale (fun x => x.1.p) scale := soft_points.of_le fun _ => Nat.le_mul_of_pos_left _ (NeZero.pos _)
  staircase_sizes _ _ _ soft_length ⟨inferInstance, prime.of_le fun _ => (Nat.card_zmod _).le⟩
    ⟨inferInstance, soft_points.of_le fun x => Nat.card_eq_fintype_card.trans_le x.1.card_points⟩
    (((Soft.const 2).mul' prime).of_le fun x => width_scalar x.1)
    (((Soft.const 2).mul' soft_points).of_le fun x => width_point x.1)
    (((Soft.const 3).mul' (soft_points.pow (m := 2))).of_le fun x => width_marked x.1)

/-- The bits of one run. -/
theorem staircase_work : ∃ C, ∀ x : Σ s : Shape, s.Code,
    width (stair (ofGenerator x.2) 0 0).Data + (staircaseOf x).work ≤ C * (x.1.n * x.1.p) ^ 27 :=
  let ⟨first, rounds, bits⟩ := staircaseOf_sizes
  have work : Soft scale (fun x => (staircaseOf x).work) fun x => 26 * scale x :=
    (rounds.soft.mul' bits.soft).of_le fun _ => work_le_cost _
  (first.soft.mono.add work).exists_le_pow fun _ => NeZero.ne _

/-- The messages and bits of all runs. -/
theorem crudeBounds_of_sends {P} {C : ℕ} (sends : Cancellation.Sends P (fun x => (staircaseOf x).length)
    (fun x => x.1.precision) fun x => C * (x.1.n * x.1.p) ^ 27) : Statements.CrudeBounds P := by
  obtain ⟨K, sends⟩ := sends
  have rounds : Soft scale (fun x => (staircaseOf x).length) fun x => 4 * scale x := staircaseOf_sizes.2.1.soft
  have points := soft_points
  have length := soft_length
  have messages : Soft scale (fun x => 2 * ((staircaseOf x).length + 2)) fun x => 7 * scale x := by size
  have bits : Soft scale (fun x => K * Cancellation.traffic (staircaseOf x).length x.1.precision (C * (x.1.n * x.1.p) ^ 27))
    fun x => 40 * scale x := by size
  obtain ⟨C₁, few⟩ := messages.exists_le_pow fun _ => NeZero.ne _
  obtain ⟨C₂, short⟩ := bits.exists_le_pow fun _ => NeZero.ne _
  exact ⟨C₁ + C₂, fun s x => ⟨(sends _).1.trans_le ((few ⟨s, x⟩).trans (Nat.mul_le_mul_right _ le_self_add)),
    (sends _).2.mono (mod_cast (short ⟨s, x⟩).trans (Nat.mul_le_mul_right _ le_add_self))⟩⟩

end AnyHardCode.LargeField
