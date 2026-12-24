import Vrf.Ring.Cipher.MainHide
import Vrf.Ring.Cipher.MainSound
import Vrf.Ring.Quantum.MainSound
import Vrf.Ring.Witness.Hashed
/-! # The code's suite at values of the Rust code, and bounds read back at the code's parameters -/
noncomputable section
namespace Vrf.Ring.Code.Witness
open Common Classical Vrf.Ideal Vrf.Math Vrf.Ring.Witness
open Vrf.Core (work)

/-- The digest h0 with the words 0x11…11 to 0x44…44, the first lowest. -/
def h0 : BitVec 256 := 0x4444444444444444333333333333333322222222222222221111111111111111
/-- Thirteen blocks with one bit set: bit b of block n. -/
def lone (n : Fin 13) (b : ℕ) : Fin 13 → BitVec 128 := fun i => if i = n then .twoPow 128 b else 0
variable (s : ℕ) (X M : Type)
/-- **Inputs,** as rust/src/oracle.rs forms them. In expand_seeds, block i at the position p is h0[0] xor i below h0[1] xor p, and
leaf 7 of group 3 has p = 22,608. In expand_challenge, entry i is the domain (12 for R, 13 for χ) times 2^56, xor i. R has rows of
1,203 entries and ends at 4,811, and χ ends at 2,543. If the cipher is left out, a commitment is its first two inputs. -/
def Inputs : Prop := let a := aes s X M; let leaf : Leaf := ⟨3, idx 7⟩
    a.nb + 2 = 13 ∧ a.node h0 (5 : ℕ) 0 = 0x22222222222222271111111111111111#128 ∧ a.node h0 (5 : ℕ) 1 = 0x22222222222222271111111111111110#128 ∧
    a.leaf h0 leaf 0 = 0x2222222222227a721111111111111111#128 ∧ a.leaf h0 leaf (12 : Fin 13) = 0x2222222222227a72111111111111111d#128 ∧
    a.line (0, .inl (.inl (.inr (.k1 0)))) = 0x0c00000000000000#128 ∧ a.line (2, .inl (.inl (.inr (.k2 5)))) = 0x0c000000000009ab#128 ∧
    a.line (3, .inr (.inl (7 : Fin 8))) = 0x0c000000000012cb#128 ∧
    a.weight (.inl (.product 0)) = 0x0d00000000000000#128 ∧ a.weight (.inl (.gap 1 2 3)) = 0x0d00000000000203#128 ∧
    a.weight (.inl (.key 2)) = 0x0d00000000000544#128 ∧ a.weight (.inr (.s ⟨8, (0 : Fin 1)⟩)) = 0x0d000000000009ef#128 ∧
    (a.cut (3 : Fin 11) (a.leaf h0 leaf)).1 = 0x2222222222227a7211111111111111102222222222227a721111111111111111#256
theorem input_pins : Inputs s X M := show Inputs 0 Unit Unit by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (change (_ : BitVec _) = _; dsimp only [aes]; decide +kernel)
/-- **Outputs,** as the function leaves reads them. Blocks 0 and 1 are the commitment. The tape starts at block 2 with the 1,195 wires,
and 11 bits for each mask follow. An element of the field is its block. -/
theorem cut_pins (i : Fin 11) : let cut := (aes s X M).cut i
    (cut fun n : Fin 13 => .ofNat 128 (n + 1)).1 = 0x0000000000000000000000000000000200000000000000000000000000000001#256 ∧
    ((cut (lone 2 0)).2.1 (.k1 0) = 1 ∧ (cut (lone 2 0)).2.1 (.k1 1) = 0 ∧ (cut (lone 2 69)).2.1 (.k2 5) = 1 ∧
      (cut (lone 3 0)).2.1 (.k3 0) = 1 ∧ (cut (lone 11 42)).2.1 (.s ⟨8, (0 : Fin 1)⟩) = 1) ∧
    ((cut (lone 11 43)).2.2 (.inl (.inl (0 : Fin 8))) (0 : Fin 11) = 1 ∧ (cut (lone 11 54)).2.2 (.inl (.inl (1 : Fin 8))) (0 : Fin 11) = 1 ∧
      (cut (lone 12 46)).2.2 (.inl (.inr (3 : Fin 4))) (10 : Fin 11) = 1 ∧ (cut (lone 12 46)).2.2 (.inl (.inr (3 : Fin 4))) (9 : Fin 11) = 0) ∧
    ∀ n a, (aes s X M).toK (word n a 128) = element n a := by
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, fun _ _ => rfl⟩
  · change (_ : BitVec 256) = _; dsimp only [aes]; decide +kernel
  all_goals change (_ : ZMod 2) = _; dsimp only [aes, mask]; decide +kernel

variable [Fintype X] (W₀ : Ideal.World)
/-- Soundness in the model's hashes, and against classical calls in both suites, with the counts as numbers. -/
theorem sound_reads : ((salted s).scheme X M W₀).QSound (.random Vole.Pt.law) (fun q d h => soundErr 4 (work q d (h + 181504))) ∧
    ∃ u : (salted s).Outputs (saltedLanes s) X M,
      (((salted s).called _ X M W₀ u).CSound (.random ((salted s).called _ X M W₀ u).ν) fun h =>
        4 * (h + 181536) / 2 ^ 128 + 2 * (h + 181536) ^ 2 / 2 ^ 256) ∧
      ((aes s X M).scheme u W₀).CSound (Setup.Aes.ideal u) fun h => 6 * (h + 1299984) / 2 ^ 128 + 3 * (h + 1299984) ^ 2 / 2 ^ 256 := by
  obtain ⟨u⟩ := outputs_exist (salted s) (saltedLanes s) X M
  obtain ⟨a, b, c, -⟩ := Top.codeBinds s X M
  obtain ⟨n, k, m⟩ := counts s X M
  refine ⟨?_, u, ?_, ?_⟩
  · have := Top.modelSound _ X M W₀ a; rw [n] at this; convert this using 6; norm_num
  · have := (Top.calledSound _ _ X M W₀ u a).2; rw [k, n] at this; convert this using 6 <;> norm_num
  · have := Top.aesSoundClassical _ _ X M W₀ u _ a b c
    simp only [m, n, add_assoc] at this
    convert this using 6 <;> norm_num
/-- Zero knowledge in the suite Aes: below 2^-21 for 2^64 proofs, 24 bytes of salt and the work 2^80, and below 2^-14 for 2^32 proofs,
16 bytes and the work 2^64. -/
theorem hides_reads (G : Type) (RG : G → Type) (E : Env G RG) (t : Quantum.Tabled E fun _ => true) (q d h : ℕ) :
    (∀ (u : Setup.Outputs _ (saltedLanes 192) X M) B, Scheme.Wants.Fits _ B q d h (2 ^ 64) → work q d h ≤ 2 ^ 80 →
      ((aes 192 X M).told u W₀).gap E (Setup.Aes.ideal u) B ≤ 5 / 2 ^ 24 + 1 / 2 ^ 42) ∧
    ∀ (u : Setup.Outputs _ (saltedLanes 128) X M) B, Scheme.Wants.Fits _ B q d h (2 ^ 32) → work q d h ≤ 2 ^ 64 →
      ((aes 128 X M).told u W₀).gap E (Setup.Aes.ideal u) B ≤ (3 + 2 ^ 17) / 2 ^ 32 + 1 / 2 ^ 63 := by
  refine ⟨fun u B f w => ((Top.codeAesHides X M W₀).1 u G RG E B q d h _ t f).trans ?_,
    fun u B f w => ((Top.codeAesHides X M W₀).2 u G RG E B q d h _ t f).trans ?_⟩ <;> dsimp only <;> rw [if_pos le_rfl]
  · have : √(work q d h / 2 ^ 128) ≤ 1 / 2 ^ 24 := Real.sqrt_le_iff.2 ⟨by positivity, by linarith⟩
    linarith
  · have : √(work q d h / 2 ^ 128) ≤ 1 / 2 ^ 32 := Real.sqrt_le_iff.2 ⟨by positivity, by linarith⟩
    rw [show √((2 ^ 32 : ℕ) : ℝ) = 2 ^ 16 from (Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)).2 (by norm_num)]
    linarith
end Vrf.Ring.Code.Witness
