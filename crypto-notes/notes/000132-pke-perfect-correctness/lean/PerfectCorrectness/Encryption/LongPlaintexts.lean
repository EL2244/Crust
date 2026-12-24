import PerfectCorrectness.Definitions
import Shared.Complexity.PolyTime.Bits.Renaming
import Shared.Cryptography.PublicKey.Conversions
import Shared.Cryptography.PublicKey.Repetition

/-!
# From one bit to any number of bits (Remark 7.5(c))

Independent copies of a perfectly correct scheme for one bit send a uniform key, and the key serves as a one-time pad.
-/

noncomputable section
namespace PerfectCorrectness
open Complexity Cryptography Filter Shared

section OneLength
variable {PK SK M C PK' SK' C' : Type} {S : ℕ} {ε δ : ℝ}

/-- The same scheme, with its keys and ciphertexts written in another way. -/
def rewritten (E : Encryption PK SK M C) (φ : PK ≃ PK') (ψ : SK ≃ SK') (χ : C ≃ C') : Encryption PK' SK' M C' where
  gen := E.gen.map fun k => (φ k.1, ψ k.2)
  enc pk m := (E.enc (φ.symm pk) m).map χ
  dec sk c := E.dec (ψ.symm sk) (χ.symm c)

variable {E : Encryption PK SK M C} {φ : PK ≃ PK'} {ψ : SK ≃ SK'} {χ : C ≃ C'}

theorem correct_rewritten (h : E.Correct δ) : (rewritten E φ ψ χ).Correct δ := by
  simpa [Encryption.Correct, Encryption.error, rewritten] using h

theorem view_rewritten (m : PK' → M) :
    (rewritten E φ ψ χ).view m = (E.view fun pk => m (φ pk)).map fun v => (φ v.1, χ v.2) :=
  Law.ext' fun _ => by simp [Encryption.view, rewritten]

theorem error_toKEM_eq_zero [Finite M] [Nonempty M] (h : E.Correct 0) : E.toKEM.error = 0 :=
  h.toKEM.antisymm (Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _)

/-- A pad that looks uniform hides a plaintext even if that is chosen after the public key is seen. -/
theorem cpa_toEncryption [AddCommGroup M] [Finite M] [Bits M] [LinearBits M] [Bits PK] [Bits C] {E : KEM PK SK C M}
    (h : E.CPA (2 * S + len M) ε) : E.toEncryption.CPA S (2 * ε) := by
  have padded (m : PK → M) (hm : HasCirc m S) :
      E.toEncryption.view m ≈[S, ε] (E.session.map Prod.fst).bind fun v => (unif M).map fun u => (v.1, v.2, u) := by
    have sum : HasCirc (fun v : (PK × C) × M => v.2 + m v.1.1) (0 + S + len M) :=
      IsProj.id.snd.hasCirc.add (hm.comp_proj IsProj.id.fst.fst)
    have close := Indist.map (s' := S) h ((IsProj.id.fst.fst.hasCirc (s := 0)).prodMk
      ((IsProj.id.fst.snd.hasCirc (s := 0)).prodMk sum)) (by omega)
    have uniform (v : PK × C) := congrArg (·.map fun u => (v.1, v.2, u)) (law_add_right (m v.1))
    rw [← Law.bind_congr _ uniform]
    exact close
  exact fun m m' hm hm' => two_mul ε ▸ (padded m hm).trans (padded m' hm').symm

end OneLength

/-- Keys and ciphertexts that are made of bits can be written as strings, with no effect on errors or security. -/
theorem exists_encryption_on_strings {PK SK M C : ℕ → Type} [∀ n, Coded (M n)] [∀ n, Bits (M n)]
    [∀ n, Bits (PK n)] [∀ n, Coded (PK n)] [∀ n, Coded (Idx (PK n))] [∀ n, AddCommGroup (PK n)] [∀ n, LinearBits (PK n)]
    [∀ n, Bits (SK n)] [∀ n, Coded (SK n)] [∀ n, Coded (Idx (SK n))] [∀ n, AddCommGroup (SK n)] [∀ n, LinearBits (SK n)]
    [∀ n, Bits (C n)] [∀ n, Coded (C n)] [∀ n, Coded (Idx (C n))] [∀ n, AddCommGroup (C n)] [∀ n, LinearBits (C n)]
    {E : ∀ n, Encryption (PK n) (SK n) (M n) (C n)} (h : Encryption.IsEfficient E)
    (hPK : PSpace enc PK := by ptime) (hSK : PSpace enc SK := by ptime) (hC : PSpace enc C := by ptime) :
    ∃ (p s c : ℕ → ℕ) (E' : ∀ n, Encryption (Str (p n)) (Str (s n)) (M n) (Str (c n))), Encryption.IsEfficient E' ∧
      (∀ n δ, (E n).Correct δ → (E' n).Correct δ) ∧ (∀ n S ε, (E n).Hides S ε → (E' n).Hides S ε) ∧
      ∀ n S ε, (E n).CPA S ε → (E' n).CPA S ε := by
  obtain ⟨p, φ, hp, hφ, write_pk, read_pk⟩ := hPK.exists_rename
  obtain ⟨s, ψ, hs, -, write_sk, read_sk⟩ := hSK.exists_rename
  obtain ⟨c, χ, hc, hχ, write_text, read_text⟩ := hC.exists_rename
  have wires (n) : IsProj fun v : PK n × C n => (φ n v.1, χ n v.2) := ((hφ n).prodCongr (hχ n)).proj
  refine ⟨p, s, c, fun n => rewritten (E n) (φ n) (ψ n) (χ n), ?_, fun _ _ => correct_rewritten,
    fun n S ε hides m m' => ?_, fun n S ε cpa m m' hm hm' => ?_⟩
  · constructor <;> dsimp only [rewritten] <;> efficient [h.gen.call, h.enc.call₂, h.dec.call₂]
  · simpa only [view_rewritten] using (hides m m').map_proj (wires n)
  · simpa only [view_rewritten] using (cpa _ _ (hm.comp_proj (hφ n).proj) (hm'.comp_proj (hφ n).proj)).map_proj (wires n)

/-- The lengths of the strings that an efficient mechanism writes can be computed. -/
theorem ptime_lengths_of_kem {p s c k : ℕ → ℕ} {E : ∀ n, KEM (Str (p n)) (Str (s n)) (Str (c n)) (Str (k n))}
    (h : KEM.IsEfficient E) : PTime enc p ∧ PTime enc s ∧ PTime enc c ∧ PTime enc k := by
  obtain ⟨_, keys, -⟩ := (samplable_iff.1 h.gen).exists_ptime
  obtain ⟨_, sent, -⟩ := (h.encaps.call .self keys.fst).exists_ptime
  exact ⟨(PSample.pure keys.fst).length, (PSample.pure keys.snd).length, (PSample.pure sent.fst).length,
    (PSample.pure sent.snd).length⟩

theorem isEfficient_toEncryption {p s c k : ℕ → ℕ} {E : ∀ n, KEM (Str (p n)) (Str (s n)) (Str (c n)) (Str (k n))}
    (h : KEM.IsEfficient E) : Encryption.IsEfficient fun n => (E n).toEncryption := by
  obtain ⟨-, -, -, hk⟩ := ptime_lengths_of_kem h
  constructor <;> dsimp only [KEM.toEncryption, Pi.sub_def] <;> efficient [h.gen.call, h.encaps.call, h.decaps.call₂]

theorem isEfficient_toKEM {p s m c : ℕ → ℕ} {E : ∀ n, Encryption (Str (p n)) (Str (s n)) (Str (m n)) (Str (c n))}
    (h : Encryption.IsEfficient E) (hm : PTime enc m) : KEM.IsEfficient fun n => (E n).toKEM := by
  constructor <;> dsimp only [Encryption.toKEM] <;> efficient [h.gen.call, h.enc.call₂, h.dec.call₂]

/-- Send a uniform key bit by bit. -/
theorem PerfectKEMExists.of_one_bit {PK SK C : ℕ → Type} [∀ n, Bits (PK n)] [∀ n, Coded (PK n)] [∀ n, Coded (Idx (PK n))]
    [∀ n, Coded (SK n)] [∀ n, Bits (C n)] [∀ n, Coded (C n)] [∀ n, Coded (Idx (C n))]
    {E : ∀ n, Encryption (PK n) (SK n) F2 (C n)} (efficient : Encryption.IsEfficient E) (perfect : ∀ n, (E n).Correct 0)
    (hides : Polynomially fun n => (E n).Hides) (hPK : PSpace enc PK := by ptime) (hC : PSpace enc C := by ptime)
    (short : Bounded enc PK := by ptime) : PerfectKEMExists := by
  intro k hk
  have hk := hk.ptime
  obtain ⟨p, s, c, bit, hbit, same⟩ := efficient.on_strings hPK hC short
  obtain ⟨_, keys, -⟩ := (samplable_iff.1 hbit.gen).exists_ptime
  have hp := (PSample.pure keys.fst).length
  have hs := (PSample.pure keys.snd).length
  have hc := (hbit.enc.call₂ .self keys.fst (.const 0)).length
  obtain ⟨_, _, _, long, hlong, correct, secure, -⟩ := exists_encryption_on_strings (hbit.bitwise hk)
  refine ⟨_, _, _, fun n => (long n).toKEM, isEfficient_toKEM hlong hk, fun n => ?_, ?_⟩
  · exact error_toKEM_eq_zero (correct n 0 (((same n 0 0).1 (perfect n)).bitwise.mono (by simp)))
  · refine hides.of_reduces (.linear (by monotonic) (by monotonic) (.const 1) (.const 0)
      (polyBounded_of_pbound hk.pbound) ?_)
    exact .of_forall fun n S ε _ h => (secure n _ _ (((same n _ _).2.2 h).copies _ _)).toKEM.mono (by omega) (by simp)

/-- Use the key as a one-time pad. -/
theorem PerfectKEMExists.perfectEncryptionExists (h : PerfectKEMExists) : PerfectEncryptionExists := by
  intro m hm
  obtain ⟨p, s, c, E, efficient, perfect, secure⟩ := h m hm
  obtain ⟨hp, hs, hc, hm⟩ := ptime_lengths_of_kem efficient
  obtain ⟨_, _, _, E', hE', correct, -, cpa⟩ := exists_encryption_on_strings (isEfficient_toEncryption efficient)
  refine ⟨_, _, _, E', hE', fun n => correct n 0 (perfect n ▸ (E n).correct_toEncryption), ?_⟩
  refine secure.of_reduces (.linear (by monotonic) (by monotonic) (.const 2) (polyBounded_of_pbound hm.pbound) (.const 2) ?_)
  exact .of_forall fun n S ε _ h => cpa n _ _ (cpa_toEncryption (h.mono (by simp) le_rfl))

end PerfectCorrectness
