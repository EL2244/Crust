import Proof.Game.Joint
import Proof.Game.Sampler
import Proof.Game.Sanity
import Proof.General
import Proof.Twin.Bytes

/-! # The claims on byte strings, distances and games -/
namespace HashToGroup.Claim
open Standards Sp800186 HashToGroup.Game
open Sec1 (clog2)
open HashToGroup.Proof (Consts ConstsFourth k384 k521)

variable {p : ℕ} [NeZero p] [GF.OddPrime p] (E : Weierstrass (GF p)) [Admissible E] {L : ℕ}

theorem total (bytes : Vector Byte (2 * L)) :
    Represents E (DERIVE E L bytes) (onBytes E L bytes) ∧ onBytes E L bytes ≠ 0 := by
  obtain ⟨h1, h2⟩ := (twin E).ψ_formB (.byRule _) (mix (halves L bytes))
  exact ⟨h2, fun e => Consts.mapCore_ne_zero _ _ _ (h1.symm.trans ((congrArg _ e).trans (map_zero _)))⟩

theorem onto (hL : clog2 p ≤ 8 * L) (P : E.Point) (hP : P ≠ 0) : ∃ bytes, onBytes E L bytes = P := by
  let _ : (curve E).Layout := ⟨L, hL⟩
  obtain ⟨b, e⟩ := HashToGroup.Proof.derive_onto (.byRule _) (((twin E).ψ.map_ne_zero_iff (x := P)).2 hP)
  obtain ⟨X, rfl⟩ := (inputEquiv _).surjective b
  exact ⟨X, (twin E).ψ.injective (((twin E).ψ_onBytes _ X).trans e)⟩

theorem bias_onPairs : bias (onPairs E) ≤ |(τ E : ℝ)| / (2 * p) + 8 / p := by
  rw [(twin E).bias_onPairs (.byRule _), ← (twin E).trace_eq]
  exact Consts.tv_mapMixed_le _

theorem bias_onBytes (hL : clog2 p ≤ 8 * L) :
    bias (onBytes E L) ≤ bias (onPairs E) + 2 * (1 - p / 2 ^ clog2 p) := by
  let _ : (curve E).Layout := ⟨L, hL⟩
  rw [(twin E).bias_onPairs (.byRule _), (twin E).bias_onBytes (L := L) rfl (.byRule _)]
  exact (HashToGroup.Proof.tv_fromBytes_le _).trans_eq (by rw [← HashToGroup.Proof.one_sub_eq]; rfl)

theorem bias_numbers : bias (onBytes E384 48) ≤ 1 / 2 ^ 195 ∧ bias (onBytes E521 66) ≤ 1 / 2 ^ 263 :=
  ⟨(twin384.bias_onBytes (L := 48) rfl _).trans_le HashToGroup.Proof.tv_bytesMixed_384,
   (twin521.bias_onBytes (L := 66) rfl _).trans_le HashToGroup.Proof.tv_bytesMixed_521⟩

theorem write_read (hL : clog2 p ≤ 8 * L) (h : GF p × GF p) (pad) :
    (write L h pad).map (halves L) = some h := by
  have one (x : GF p) (pad : Pad p L) : ∃ a, Rfc8017.I2OSP (x.val + pad * 2 ^ clog2 p) L = some a ∧ half a.toList = x := by
    have hx : x.val < 2 ^ clog2 p := x.val_lt.trans_le (Sec1.le_two_pow_clog2 p)
    have : x.val + pad * 2 ^ clog2 p < 256 ^ L := by
      rw [show 256 ^ L = 2 ^ (8 * L - clog2 p) * 2 ^ clog2 p by rw [← pow_add, Nat.sub_add_cancel hL, pow_mul]; rfl]
      nlinarith [Nat.mul_le_mul_right (2 ^ clog2 p) pad.isLt]
    refine ⟨_, dif_neg this.not_ge, ?_⟩
    rw [half, Rfc8017.OS2IP, natOfBytesBE_bytesBE, BitVec.toNat_ofNatLT, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hx, GF.ofNat_val]
  obtain ⟨a, ha, ea⟩ := one h.1 pad.1
  obtain ⟨b, hb, eb⟩ := one h.2 pad.2
  simp [write, halves, ha, hb, ea, eb, Vector.toList_cast, Vector.toList_append, List.take_left', List.drop_left']

theorem round_trip (hL : clog2 p ≤ 8 * L) {k} (P : E.Point) (coins bytes) (e : INVERT E L k P.1 coins = some bytes) :
    onBytes E L bytes = P :=
  let _ : (curve E).Layout := ⟨L, hL⟩
  (twin E).round_trip (.byRule _) (Admissible.p_mod E) P coins bytes e

theorem invert_numbers :
    inverseBias (fun P : E384.Point => INVERT E384 48 256 P.1) ≤ 1 / 2 ^ 195 + 1 / 2 ^ 255 ∧
    inverseBias (fun P : E521.Point => INVERT E521 66 320 P.1) ≤ 1 / 2 ^ 263 + 1 / 2 ^ 319 :=
  ⟨(twin384.inverseBias_INVERT (L := 48) rfl _ (by decide +kernel) _).trans_le HashToGroup.Proof.simulator_384.2,
   (twin521.inverseBias_INVERT (L := 66) rfl _ (by decide +kernel) _).trans_le HashToGroup.Proof.simulator_521.2⟩

section
variable (M : Type) [DecidableEq M]

theorem indifferentiable_384 :
    Indifferentiable (M := M) (onBytes E384 48) (samplerSim fun P coins => (INVERT E384 48 256 P.1 coins).getD 0)
      (1 / 2 ^ 195 + 1 / 2 ^ 255) :=
  indifferentiable_of_sampler _ _ ((twin384.jointDist_eq (L := 48) rfl _ 256).trans_le HashToGroup.Proof.jointDist_384)

theorem indifferentiable_521 :
    Indifferentiable (M := M) (onBytes E521 66) (samplerSim fun P coins => (INVERT E521 66 320 P.1 coins).getD 0)
      (1 / 2 ^ 263 + 1 / 2 ^ 319) :=
  indifferentiable_of_sampler _ _ ((twin521.jointDist_eq (L := 66) rfl _ 320).trans_le HashToGroup.Proof.jointDist_521)

theorem simulator_asks_once {X Y Ω : Type} [Fintype Ω] [Nonempty Ω] (sample : Y → Ω → X) (m : M) (s) :
    ((samplerSim sample).step m s).Asks 1 := by
  unfold samplerSim; dsimp only; split <;> simp [Prog.Asks]

end

end HashToGroup.Claim
