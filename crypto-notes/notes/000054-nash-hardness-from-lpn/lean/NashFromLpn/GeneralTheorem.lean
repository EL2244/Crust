import NashFromLpn.Boxes
import NashFromLpn.HardLines
import PathHiding.Assembly.Parameters
import Shared.Cryptography.OneWay.Generator

/-!
# A one-way function and a compressing obfuscator give hard lines (Theorem 5.6, Section 9.2)

The sampler draws an obfuscator, publishes a tree of boxes with it (`Boxes`), and outputs the walk through these boxes
(`HardLines`). What is left for this file is the choice of the parameters.
-/

noncomputable section
set_option synthInstance.maxSize 4096
namespace NashFromLpn
open Complexity Cryptography PathHiding

private theorem two_small_errors {S S' : ℕ} (two : 2 ≤ S) (le : S ^ 2 ≤ S') : (1 / S' + 1 / S' : ℝ) ≤ 1 / S := by
  have half := one_div_natCast_le (S := 2 * S) (T := S') (by omega) (by nlinarith)
  refine (add_le_add half half).trans_eq ?_
  push_cast
  ring

/-- **At one length.** Strong primitives give hard lines, with a polynomial loss. -/
theorem lines_from_primitives : ∃ (lines : Primitives → Law MeteredLine) (k c : ℕ) (C : Primitives → ℕ),
    Samplable lines ∧ PBound enc C ∧ ∀ I S T, C I ≤ S → S ^ c ≤ T → Strong I k T → HardLines (lines I) S (1 / S) := by
  obtain ⟨E, k, C, computed, hC, hardBoxes⟩ := boxes_from_primitives
  obtain ⟨lines, B, c, samplable, hB, hardLines⟩ :=
    lines_from_boxes (Primitives.ptime_N .self) (Primitives.ptime_G .self) computed
  refine ⟨lines, k, 2 * (c + 1) + 1, fun I => B I + C I + 2, samplable_iff.2 samplable, (hB.add hC).add (.const 2), ?_⟩
  intro I S T (large : B I + C I + 2 ≤ S) room strong
  have boxes := hardBoxes I (S ^ (2 * (c + 1))) T (Nat.pow_pos (by omega))
    (le_trans (by rw [pow_succ' S]; gcongr; omega) room) strong
  have fits : (B I + S) ^ c ≤ S ^ (2 * (c + 1)) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (by nlinarith) c).trans (Nat.pow_le_pow_right (Nat.pow_pos (by omega)) c.le_succ)
  exact (hardLines I S _ (boxes.mono fits le_rfl)).mono le_rfl
    (two_small_errors (by omega) (Nat.pow_le_pow_right (by omega) (by omega)))

/-- **Theorem 5.6,** at either level. The key length is the security parameter, and the obfuscator is taken for circuits whose
size is a large power of it. -/
theorem hardLinesExist_of_primitives {L : Level} [L.IsStandard] (oneWay : OneWayFunctionExists L)
    (obfuscator : CompressingObfuscatorExists L) : HardLinesExist L := by
  obtain ⟨lines, k, c, C, samplable, hC, hard⟩ := lines_from_primitives
  obtain ⟨l, s, r, G, O, hr, hI, generator, obfuscator⟩ := exists_primitives oneWay.generatorExists obfuscator k
  let I (p : Σ n, Str (r n)) : Primitives := ⟨p.1, _, _, G p.1, O p.1 p.2⟩
  refine ⟨fun n => (unif (Str (r n))).bind fun w => lines (I ⟨n, w⟩), samplable_iff.2 (.bind (by ptime) (samplable.call hI)), ?_⟩
  -- One polynomial `n ^ b` bounds the loss, whatever the coins of the setup.
  obtain ⟨Z, hZ, loss⟩ := (hC.pull I hI).exists_forall_le (by ptime)
  obtain ⟨b, polynomial⟩ := Shared.polyBounded_iff_eventually.1 (polyBounded_of_pbound hZ)
  -- Against solvers of size `S` we use the primitives at a fixed power of `S`.
  have mono : Monotonic fun n => Pseudorandom (law (G n).run) := fun _ _ _ _ _ => Indist.mono
  have mono' : Monotonic fun n S ε =>
      ((unif _).pr fun w => ¬((I ⟨n, w⟩).Suffice k ∧ (O n w).Correct ∧ (O n w).Hides S ε)) ≤ ε := fun _ _ _ _ _ h hS hε =>
    (Law.pr_mono _ fun _ bad good => bad ⟨good.1, good.2.1, fun c c' same => (good.2.2 c c' same).mono hS hε⟩).trans (h.trans hε)
  refine Level.reduce (Level.and generator obfuscator mono mono') (mono.and mono') (fun _ _ _ _ _ => HardLines.mono)
    ((b + 2) * (c + 1)) ?_
  filter_upwards [polynomial, Filter.eventually_ge_atTop 2] with n polynomial two S hS long ⟨generator, rare⟩
  rw [← Nat.cast_pow] at generator rare
  have power {i j : ℕ} (le : i ≤ j) : S ^ i ≤ S ^ j := Nat.pow_le_pow_right (by omega) le
  -- Almost all coins `w` give strong primitives, and for each of these the line is hard.
  have each (w : Str (r n)) := hard (I ⟨n, w⟩) (S ^ (b + 2)) (S ^ ((b + 2) * (c + 1)))
    ((loss _).trans (polynomial.trans ((Nat.pow_le_pow_left hS b).trans (power (by omega)))))
    ((pow_mul ..).ge.trans (power (by gcongr; omega)))
  refine (HardLines.bind _ (by positivity) fun w (good : _ ∧ _ ∧ _) => each w ⟨good.1, good.2.1, long, generator, good.2.2⟩).mono
    (Nat.le_self_pow (by omega) S) (le_trans ?_ (two_small_errors (by omega) (power (Nat.le_add_left 2 b))))
  exact add_le_add le_rfl <| rare.trans <|
    one_div_natCast_le (Nat.pow_pos (by omega)) (power (Nat.le_mul_of_pos_right _ c.succ_pos))

end NashFromLpn
