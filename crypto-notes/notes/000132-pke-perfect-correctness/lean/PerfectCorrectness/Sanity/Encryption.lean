import PerfectCorrectness.Encapsulation
import Shared.Complexity.PolyTime.Circuit.Netlist
import Shared.Complexity.PolyTime.Circuit.Sized
import Shared.Cryptography.PublicKey.SahaiWaters

/-!
# The notions of encryption and obfuscation, compared with the usual ones

Our hypotheses ask no more than the library's standard notions, in which the error is negligible. Our conclusions give
no less. For obfuscation the second part is the library's `PerfectObfuscationExists.obfuscationExists`, and with a
pseudorandom generator that notion gives encryption (`ObfuscationExists.encryptionExists`).
-/

noncomputable section
namespace PerfectCorrectness
open Complexity Cryptography Filter

variable {L : Level} [L.IsStandard]

/-- A negligible error is at most 1/4 in the end. -/
theorem eventually_quarter {P : ℕ → ℕ → ℝ → Prop} (h : L P) (hP : Monotonic P) : ∀ᶠ n in atTop, P n 4 (1 / 4) := by
  filter_upwards [Level.polynomially h hP 1, eventually_ge_atTop 4] with n h large
  exact_mod_cast hP.of_le (S := 4) h (by norm_num) (by simpa using large)

/-- Faulty encryption exists exactly if encryption exists in the usual sense. -/
theorem faultyEncryptionExists_iff : FaultyEncryptionExists L ↔ EncryptionExists L := by
  refine ⟨FaultyEncryptionExists.encryptionExists, fun ⟨p, s, c, E, hE, secure⟩ => ?_⟩
  refine ⟨p, s, fun _ => 0, c,
    fun n => ⟨(E n).gen, fun pk x => (E n).enc pk (x 0), fun sk y => ((E n).dec sk y).map fun x _ => x⟩, by efficient,
    ⟨hE.gen, by efficient [hE.enc.call₂], by efficient [hE.dec.call₂]⟩,
    (eventually_quarter secure (by monotonic)).mono fun n h x => (h.1 (x 0)).trans' ?_,
    Level.imp secure (by monotonic) (.of_forall fun n S ε h x x' => h.2 _ _)⟩
  have one_bit : (fun _ => x 0) = x := funext fun i => congrArg x (Subsingleton.elim (α := Fin 1) 0 i)
  exact Law.ex_mono _ fun k => Law.pr_mono _ fun y wrong right => wrong (by simpa [right] using one_bit)

/-- So does faulty key encapsulation. -/
theorem faultyKEMExists_iff : FaultyKEMExists L ↔ EncryptionExists L := by
  rw [← faultyEncryptionExists_iff]
  refine ⟨FaultyKEMExists.faultyEncryptionExists, fun ⟨p, s, m, c, E, hm, hE, correct, hides⟩ => ?_⟩
  exact ⟨p, s, c, m, fun n => (E n).toKEM, isEfficient_toKEM hE (by have := hm.ptime; ptime),
    correct.mono fun _ h => h.toKEM, Level.imp hides (by monotonic) (.of_forall fun _ _ _ h => h.toKEM)⟩

theorem PerfectEncryptionExists.encryptionExists (h : PerfectEncryptionExists) : EncryptionExists Polynomially :=
  let ⟨p, s, c, E, hE, perfect, secure⟩ := h (fun _ => 1) (by efficient)
  FaultyEncryptionExists.encryptionExists ⟨p, s, fun _ => 0, c, E, by efficient, hE,
    .of_forall fun n => (perfect n).mono (by norm_num), secure.imp (.of_forall fun _ _ _ h => h.hides)⟩

theorem PerfectKEMExists.encryptionExists (h : PerfectKEMExists) : EncryptionExists Polynomially :=
  h.perfectEncryptionExists.encryptionExists

/-- An obfuscator in the usual sense is a faulty one: repeat the one output `n` times. -/
theorem FaultyObfuscationExists.of_obfuscationExists (h : ObfuscationExists Polynomially) : FaultyObfuscationExists := by
  obtain ⟨p, O, hO, secure⟩ := h
  have repeated : PTime (ext enc fun n => Gates (Fin n) (Fin 1) n) fun q => q.2.rename id fun _ : Fin q.1 => 0 :=
    (PTime.var.uGates.relabel (φ := fun _ => id) .var (.const 0)).ptime (by ptime)
  refine ⟨p, fun n => ⟨fun C => (O n).obf (C.rename id fun _ => 0),
    fun program x _ => if h : 0 < n then (O n).eval program x ⟨0, h⟩ else 0⟩,
    ⟨by efficient [hO.obf.call], by efficient [hO.eval.call₂]⟩, ?_, secure.imp (.of_forall fun n S ε h C C' same => ?_)⟩
  · filter_upwards [eventually_quarter secure (by monotonic), eventually_gt_atTop 0] with n h pos C x
    refine (h.1 _).trans' (Law.pr_mono _ fun program wrong right => wrong (funext fun j => ?_))
    rw [dite_eq_left pos, right, Gates.run_rename, Subsingleton.elim j 0]
    rfl
  · exact h.2 _ _ (funext fun x => by rw [Gates.run_rename, Gates.run_rename, same])

end PerfectCorrectness
