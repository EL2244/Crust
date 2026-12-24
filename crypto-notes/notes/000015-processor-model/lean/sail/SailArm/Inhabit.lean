import SailArm.Program
import SailArm.Witness2
/-! # The hypotheses of Simulates can hold -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

def symAt (I : Image) (data : List Nat) : Sym → W
  | .code i => 0 + BitVec.ofNat 64 (4 * I.pos.getD i 0)
  | .data j => BitVec.ofNat 64 (data.getD j 0)
instance : Decidable (Resolves w w' d pc t) := by unfold Resolves; infer_instance
/-- the words of I, at address 0, give the addresses of symbols -/
def resolved (I : Image) (data : List Nat) (c : List Instr) : Bool := c.zipIdx.all fun (x, i) => match x.mn, x.ops with
  | .a (.adr d), [.mem m] => m.sym.all fun l => decide (Resolves (I.words.getD (I.pos.getD i 0) 0) (I.words.getD (I.pos.getD i 0 + 1) 0) d (symAt I data (.code i)) (symAt I data l + m.disp))
  | _, _ => true
theorem inhabited (data) (h : check I p.code fs I.pos 0 I.words = true) (small : 4 * I.words.length ≤ 2 ^ 21) (res : resolved I data p.code = true) : Inhabited' p I := by
  intro i0 reg mem bits
  have row (i) (hi : i < p.code.length) : I.pos.getD i 0 < I.pos.getD (i + 1) 0 ∧ I.pos.getD i 0 < I.words.length := by
    obtain ⟨a, b, pa, pb, _, _, _, hw, m, _⟩ := check_row _ _ _ _ h i _ (List.getElem?_eq_getElem hi)
    simp only [Nat.zero_le, if_true, Nat.sub_zero] at hw
    simp [pa, pb, m.2, (List.getElem?_eq_some_iff.1 hw).1]
  have mono (i d) (hi : i + d < p.code.length) : I.pos.getD i 0 + d ≤ I.pos.getD (i + d) 0 := by
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih => have := ih (by omega); have := row (i + d) (by omega); rw [← Nat.add_assoc, ← Nat.add_assoc]; omega
  have inj (i j) (hi : i < p.code.length) (hj : j < p.code.length) (e : symAt I data (.code i) = symAt I data (.code j)) : i = j := by
    have := congrArg BitVec.toNat e; have := row i hi; have := row j hj
    simp only [symAt, BitVec.toNat_add, BitVec.toNat_ofNat, show BitVec.toNat (0 : W) = 0 from rfl] at *
    rcases Nat.le_total i j with l | l <;> obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l
    · have := mono i d hj; omega
    · have := mono j d hi; omega
  let code (a : W) : Option (Instr × W) := open Classical in
    if h : ∃ i, i < p.code.length ∧ symAt I data (.code i) = a then some (p.code[h.choose]'h.choose_spec.1, symAt I data (.code (h.choose + 1))) else none
  let s : State := ⟨reg, fun a => if a.toNat < 4 * I.words.length then (I.words.getD (a.toNat / 4) 0).extractLsb' (8 * (a.toNat % 4)) 8 else mem a, symAt I data (.code i0)⟩
  obtain ⟨σ, R, N⟩ := witness s bits
  refine ⟨twoBlocks, 0, ⟨code, symAt I data⟩, s, σ, fun i x hx => ?_, ⟨by simp; omega, fun _ => rfl, fun k => I.words.getD k 0, fun k l => ?_, fun k w h _ => by simp [h], fun i x d l disp hx mn ho => ?_⟩,
    R, rfl, rfl, fun a l => if_neg (by omega), fun a l => ⟨_, (if_neg (by omega)).trans (if_pos (by omega)), rfl⟩, N⟩
  · obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hx
    have e : ∃ j, j < p.code.length ∧ symAt I data (.code j) = symAt I data (.code i) := ⟨i, hi, rfl⟩
    simp only [code, dif_pos e, inj _ _ e.choose_spec.1 hi e.choose_spec.2]
  · have t (j) (hj : j < 4) : (0 + BitVec.ofNat 64 (4 * k) + BitVec.ofNat 64 j : W).toNat = 4 * k + j := by simp; omega
    have pg (va : W) (h : va.toNat < 2 ^ 21) : twoBlocks.at va = some ⟨0x40000000 + 4096 * (va.toNat / 4096), true, false, true⟩ := if_pos (by omega)
    have t0 := t 0 (by omega); rw [BitVec.add_zero] at t0
    refine ⟨by omega, ⟨_, pg _ (by omega), rfl⟩, fun j hj => ?_⟩
    rw [← pa_add _ _ _ (by omega), R.mem _ ⟨_, pg _ (by rw [t j hj]; omega), rfl⟩]
    simp only [s, t j hj, show (4 * k + j) / 4 = k by omega, show (4 * k + j) % 4 = j by omega, show 4 * k + j < 4 * I.words.length by omega, if_true]
  · have := List.all_eq_true.1 res (x, i) (List.mem_zipIdx_iff_getElem?.2 hx)
    simp only [mn, ho, Option.all_some, decide_eq_true_eq] at this; exact this

end SailArm
