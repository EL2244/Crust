import ThreeXors.Background.Circuits.RunningDescriptions
import ThreeXors.PublicKeys.Obfuscation.ThresholdProgram
import ThreeXors.PublicKeys.PathHiding.EncodingsOfAllPrograms
import ThreeXors.PublicKeys.PathHiding.RenamingStatesAndCoins
import Foundations.Machines

/-! # Obfuscators as circuits

Proposition 14.11 with sizes of circuits. Path-hiding encodings with advantage ε give a perfectly correct obfuscator
with advantage 2^l ε for circuits with l inputs (`HasEncodings.exists_obf`). The obfuscation is an encoding of the
threshold program. -/

open scoped Classical

noncomputable section

namespace Pke.Obf

open Pke.Keys Pke.Path Unif
open scoped Crypto.PolyBd

/-- Encodings also exist for programs whose states and outputs are tuples of strings and the like. -/
theorem HasEncodings.exists_encoding {T Z S d : ℕ} {ε : ℝ} (h : HasEncodings T Z S ε) {St Out : Type} [Bits St]
    [AddCommGroup St] [LinearBits St] [Bits Out] [AddCommGroup Out] [LinearBits Out] {P : Program St Out}
    (sized : P.Sized d T) :
    ∃ (r b : ℕ) (B : Encoding St Out (V r) (V b) d), B.Sized Z ∧ B.Correct P 0 ∧ B.Hiding P S ε := by
  obtain ⟨φ, hφ⟩ := exists_isRenaming St
  obtain ⟨ψ, hψ⟩ := exists_isRenaming Out
  have proj := hφ.proj
  obtain ⟨r, b, B, size, correct, hides⟩ := h _ _ d (P.recode φ ψ) ⟨by rw [hφ.len_eq, hψ.len_eq]; exact sized.lens,
    IsProj.comp_circ (g := fun (y : F2 → St) b => φ (y b)) (by fun_prop) (sized.next.comp_proj hφ.proj_symm),
    hψ.proj.comp_circ (sized.out.comp_proj hφ.proj_symm)⟩
  exact ⟨r, b, B.pullback φ ψ, ⟨size.lens, size.enc.comp_proj (f := fun p : St × V r => (φ p.1, p.2)) (by fun_prop),
      hψ.proj_symm.comp_circ size.read⟩,
    fun a => by
      simpa only [Program.value_recode, Encoding.pullback, ne_eq, Equiv.symm_apply_eq] using! correct (φ a),
    fun a a' z agree => hides _ _ z (agree.recode φ ψ)⟩

/-- **A form of Proposition 14.11.** If programs of size polynomial in `l + s` have encodings of size `Z`, there is a
perfectly correct obfuscator of size `Z` for `l` inputs and `s` gates, with a loss 2^l. -/
theorem HasEncodings.exists_obf : ∃ k, ∀ {l s T Z S : ℕ} {ε : ℝ}, HasEncodings T Z S ε → (l + s + 2) ^ k ≤ T →
    ∃ (r b : ℕ) (O : Obf l s r b), O.Errs 0 ∧ O.Hides S (2 ^ l * ε) ∧ r + b ≤ Z ∧ HasCirc O.obf Z ∧
      HasCirc O.eval Z := by
  -- The threshold program has size polynomial in `l + s`, so it has an encoding `B`.
  obtain ⟨u, universal⟩ := Kdm.exists_hasCirc_run
  obtain ⟨k, hk⟩ := exists_le_pow_of_polyBd (f := fun N => 96 * (2 * N) ^ 2 + 28 * N + (2 * N) ^ u) (by poly_bd)
  refine ⟨k, fun {l s T Z S ε} h large => ?_⟩
  replace large := (hk _ (Nat.le_add_left ..)).trans large
  have square : (l + s + s) ^ 2 ≤ (2 * (l + s + 2)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have power : (l + s + s + 2) ^ u ≤ (2 * (l + s + 2)) ^ u := Nat.pow_le_pow_left (by omega) u
  obtain ⟨r, b, B, sized, correct, hides⟩ := h.exists_encoding (d := l)
    (P := Threshold.program (Notions.Description.run (n := l) (s := s) (m := s)))
    ⟨by simp; omega, Threshold.hasCirc_next.mono (by simp; omega),
      ((universal l s s).comp_proj (IsProj.id.fst.prodMk IsProj.id.snd.snd.snd)).mono (by omega)⟩
  -- Obfuscate by encoding the state that holds the description, and evaluate by reading a leaf.
  refine ⟨r, b, ⟨fun p => B.enc (Threshold.plain p.1 0) p.2, fun p => B.read p.1 p.2⟩, fun c x j => ?_,
    fun c c' => Threshold.indist_plain hides, sized.lens,
    sized.enc.comp_proj ((Threshold.isProj_plain.comp (IsProj.id.fst.prodMk (.const 0))).prodMk IsProj.id.snd),
    sized.read⟩
  refine (Law.pr_mono _ fun ρ ne => ⟨x, fun e => ne ?_⟩).trans (correct (Threshold.plain c 0))
  rw [Threshold.value_plain] at e
  exact congrFun e j

end Pke.Obf
