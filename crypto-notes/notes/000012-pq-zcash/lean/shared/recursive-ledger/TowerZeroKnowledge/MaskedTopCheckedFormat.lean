import TowerZeroKnowledge.MaskedTopWitnessHiding
import TowerProofs.MaskedTopFixedFormat
import TowerProofs.NlLeafSubfields
/-! Witness independence of the masked top at the format checked by the verifier of ReferenceVerifier.safeMT. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs.ReferenceVerifier
open PT WeightExact Fmt IndexMaps
attribute [local irreducible] instFintypeQ
variable {Msg Cell : Type} [Fintype Cell] {c : Coin Cell} (dK un : Msg → ℕ → Q) {f : Fmt} {P : SlotProgramsModel.Prog} {TB : T2 Q} {D : Pads} {lb : ℕ} {q u r p v s}
/-- decidable: five mask units, the mask block inside the code, at most 192 pads in the row P, the slot of ra rb = rc -/
def tzOK (f : Fmt) (k p0 : ℕ) : Prop := 4 * f.C + f.H + 5 ≤ f.nU ∧ 256 * bmT f + 256 ≤ k ∧ 68 + 3 * f.gg + 3 * f.sp + 2 * lg f.nu ≤ 192 ∧ p0 < 2 ^ f.sp
instance (f k p0) : Decidable (tzOK f k p0) := by unfold tzOK; infer_instance
theorem blk_in {g a al U n} (x : a < 512) (y : al < 2 ^ g) (z : U + 5 ≤ n) : 2048 ≤ blk g a al U + 2048 * 2 ^ g ∧ blk g a al U + 2048 * 2 ^ g < 512 * (2 ^ g * n) := by
  have := Nat.mul_le_mul_left (2 ^ g) z; unfold blk; rw [mul_add] at this; omega
theorem tz (h : GoodT f P TB D lb q u r p v s) (m : 4096 ≤ c.n) {p0} (k : tzOK f p.k p0) : (mkT c f P D lb).TZ (c.core f.X dK (soY (2048 * 2 ^ f.gg) ((kl f).sys P)) (f.LN + 10) (lvM c un f q p) ([] : List (LvX Q Cell Msg)))
    (fix Q 32) (· < 1024) (fun a => 256 * bmT f ≤ a ∧ a < 256 * bmT f + 192) (fun a => 256 * bmT f + 192 ≤ a ∧ a < 256 * bmT f + 256) (Ico (128 * (256 * bmT f + 192)) (128 * (256 * bmT f + 256))) p0 := by
  obtain ⟨k1, k2, k3, k4⟩ := k
  have l := h.lv; have e' : 8 + 2 + (p.nv - 10) = p.nv := by omega
  have b4 : 1 * 4 ≤ bmT f := Nat.mul_le_mul (Nat.two_pow_pos _) (by omega)
  refine ⟨fun J y => ⟨fun j a e => ?_, fun i I n e => ?_⟩, fun r J y => ?_, fun u => ?_, fun i l => ?_, ⟨?_, ?_, ?_, ?_, ?_, k4⟩, fun a => ⟨fun y => ?_, by omega⟩, fun i l => by have := mem_Ico.mp l; omega,
    fun η k (l : k < 14) => by simp [Coin.core, lvM, Coin.lv, etaC, l]; omega, tfQ_indep, Coin.cdQ_ok.1, Coin.cdQ_ok.2, fun a _ => tfQ_fix a, rs_fix cantorQ _ _ _⟩
  · simp only [soS, KL.slot, plK, kl, Option.map_eq_some_iff] at e
    obtain ⟨_, ⟨U, w, rfl⟩, rfl⟩ := e
    have := blk_in (brev_lt 9 (a % 512)) (brev_lt f.gg j) (U := U) (n := f.nU - 1) (by unfold unit at w; split_ifs at w <;> (have := Option.some.inj w; omega))
    unfold bmT at y; omega
  · change (plL f.gg f.NE f.C _ _ _ _ _).map _ = _ at e
    simp only [mkT, plL, fiP, Nat.mod_add_div, Option.map_eq_some_iff] at e
    obtain ⟨_, w, rfl⟩ := e
    split_ifs at w with d; cases w
    have := (brev_lt (ns i) n).trans_le (Nat.pow_le_pow_right two_pos (ns_le i))
    generalize eN _ _ = E at *
    have := blk_in (g := f.gg) (a := brev 3 (tau (3 + f.NT) I % 8) + 8 * brev 6 (tau (3 + f.NT) I / 2 ^ (9 + f.NT - 6))) (by
      have := brev_lt 3 (tau (3 + f.NT) I % 8); have := brev_lt 6 (tau (3 + f.NT) I / 2 ^ (9 + f.NT - 6)); omega) (Nat.mod_lt E (Nat.two_pow_pos _)) (U := 4 * (E / 2 ^ f.gg) + brev (ns i) n) (n := f.nU - 1) (by omega)
    unfold bmT at y; omega
  · simp only [mkT]; refine push_nil fun a e => ?_
    have := Option.some.inj e; unfold blk at this; omega
  · show ug u < 64; have := brev_lt 3 (u / 32 % 8); have := brev_lt 3 (u % 8); unfold ug; omega
  · simp only [mkT] at l ⊢; exact ⟨by omega, fun _ _ => by omega⟩
  · show 26 + 3 * f.gg + 3 * f.sp + 2 * lg f.nu = 4 + (3 * f.gg + (3 * f.sp + (2 + 2 * (10 + lg f.nu)))); omega
  · simp only [mkT]; omega
  · show p.k ≤ 2 ^ (8 + 2 + (p.nv - 10)); rw [e']; exact (l.2.2.2.1.fit m).2.2.2.2.1
  · show 7 + (8 + 2 + (p.nv - 10)) = 6 + (f.LN + 10); omega
  · exact le_trans (show 7 + (f.gg + lb) + 5 ≤ _ by omega) (le_max_right f.sp (12 + f.gg + lb))
  · show a < p.k; omega
/-- two sets of children for one list: every view has one probability, against every strategy -/
theorem hideT (h : GoodT f P TB D lb q u r p v s) (m : 4096 ≤ c.n) {p0} (k : tzOK f p.k p0) {enc} (hd : ∀ m, dK (enc m) = (m.getD · 0)) (dX dL x) :
    let Z := mkT c f P D lb; let N := c.core f.X dK (soY (2048 * 2 ^ f.gg) ((kl f).sys P)) (f.LN + 10) (lvM c un f q p) ([] : List (LvX Q Cell Msg))
    let V := fun St W (ω : Z.Om N (fix Q 32)) => view St (Z.prover N dX dL x enc (fix Q 32) (· < 1024) (Ico (128 * (256 * bmT f + 192)) (128 * (256 * bmT f + 256))) p0
      (Z.fO N (fix Q 32) (· < 1024) (fun a => 256 * bmT f ≤ a ∧ a < 256 * bmT f + 192) (fun a => 256 * bmT f + 192 ≤ a ∧ a < 256 * bmT f + 256) W ω) (ex0 ω.2.2))
    ∀ W W', Z.Bd N dX dL x (fix Q 32) p0 W → Z.Bd N dX dL x (fix Q 32) p0 W' → ∀ St y, (pr fun ω => V St W ω = some y) = pr fun ω => V St W' ω = some y :=
  fun _ _ B B' St y => MkT.hide (tz dK un h m k) (mkT_ok dK h m _) hd B B' St y
#print axioms hideT
end TowerProofs.ReferenceVerifier
