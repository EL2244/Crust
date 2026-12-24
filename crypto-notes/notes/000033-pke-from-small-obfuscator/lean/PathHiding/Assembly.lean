import PathHiding.Assembly.Parameters
import PathHiding.Assembly.RandomSetup

/-!
# From the finite bounds to the asymptotic theorem (Section 12.1)

All losses are bounded by one polynomial that does not depend on the attacker. So the scheme is as secure as the
primitives, at the polynomial level and also at the subexponential one.
-/

noncomputable section
set_option synthInstance.maxSize 4096
namespace PathHiding
open Complexity Cryptography

/-- The arithmetic of the losses. The scheme costs `B` and then `C`, and the primitives are `T`-secure. -/
private theorem losses {n S B C T : ℕ} (pos : 0 < S) (hC : 0 < C) (room : C * (B + 1) * (S + 1) * S ≤ T) (top : T ≤ 2 ^ n) :
    S ≤ T ∧ (S + 1) * C + B ≤ T ∧ (1 / 2 ^ n : ℝ) ≤ 1 / S ∧ (C * (B * (1 / T) + (S + 1) / 2 ^ n) : ℝ) ≤ 1 / S := by
  replace room : C * (B + (S + 1)) * S ≤ T := le_trans (Nat.le.intro (k := C * B * S * S) (by ring)) room
  have self : S ≤ T := (Nat.le_mul_of_pos_left _ (Nat.mul_pos hC (by omega))).trans room
  have hT : (0 : ℝ) < T := Nat.cast_pos.2 (pos.trans_le self)
  have tiny : (1 / 2 ^ n : ℝ) ≤ 1 / T := one_div_le_one_div_of_le hT (by exact_mod_cast top)
  refine ⟨self, le_trans ?_ ((Nat.le_mul_of_pos_right _ pos).trans room), tiny.trans (one_div_natCast_le pos self), ?_⟩
  · rw [mul_add, mul_comm, add_comm]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ hC) _
  · calc (C * (B * (1 / T) + (S + 1) / 2 ^ n) : ℝ)
      _ ≤ C * (B * (1 / T) + (S + 1) * (1 / T)) := by rw [div_eq_mul_one_div (S + 1 : ℝ)]; gcongr ?_ * (_ + _ * ?_)
      _ = C * (B + (S + 1)) / T := by ring
      _ ≤ 1 / S := by rw [div_le_div_iff₀ hT (Nat.cast_pos.2 pos), one_mul]; exact_mod_cast room

theorem ccaEncryptionExists_of_steps (scheme : SchemeFromObfuscator) (secure : EncryptionIsSecure) {L : Level} [L.IsStandard]
    (generator : GeneratorExists L) (obfuscator : CompressingObfuscatorExists L) : CCAEncryptionExists L := by
  obtain ⟨e, K, gen, encrypt, decrypt, parts⟩ := scheme
  obtain ⟨e', secure⟩ := secure
  obtain ⟨l, s, r, G, O, hr, hI, generator, obfuscator⟩ := exists_primitives generator obfuscator e
  let I (p : Σ n, Str (r n)) : Primitives := ⟨p.1, _, _, G p.1, O p.1 p.2⟩
  have self : PTime enc fun n : ℕ => n := .self
  obtain ⟨pk, hpk, -⟩ := (gen.call hI).exists_ptime
  have keys : PSpace (ext enc fun n => Str (r n)) fun p => (K (I p)).PublicKey :=
    .prod (.cube (PTime.of_listed_fin hpk.fst.fst.listed))
      (.pi hpk.fst.snd.listed (.cube (PTime.of_listed_fin hpk.fst.snd.unlam.listed)))
  refine ccaEncryptionExists_of_setup (C := fun n => Blocks n × F2 × Str n) (fun p => (K (I p)).encryption) hr keys (by ptime)
    (gen.call hI) (encrypt.call hI.weaken .var) (decrypt.call hI.weaken .var) ?_
  -- One polynomial `n ^ c` bounds the losses, whatever the coins of the setup.
  have hB : PBound (ext enc fun n => Str (r n)) fun p => (I p).bound e := ((Primitives.ptime_table hI).pbound.add
    (PTime.pbound (PTree.fst (CircuitObfuscator.ptime_evalCircuit (Primitives.ptime_O hI))))).pow e
  obtain ⟨Z, hZ, loss⟩ := ((((self.weaken.pbound.add hB).add (.const 2)).pow e').mul (hB.add (.const 1))).exists_forall_le (by ptime)
  obtain ⟨c, polynomial⟩ := Shared.polyBounded_iff_eventually.1 (polyBounded_of_pbound hZ)
  have mono : Monotonic fun n => Pseudorandom (law (G n).run) := fun _ _ _ _ _ => Indist.mono
  have mono' : Monotonic fun n S ε =>
      ((unif _).pr fun w => ¬((I ⟨n, w⟩).Suffice e ∧ (O n w).Correct ∧ (O n w).Hides S ε)) ≤ ε := fun _ _ _ _ _ h hS hε =>
    (Law.pr_mono _ fun _ bad good => bad ⟨good.1, good.2.1, fun c c' eq => (good.2.2 c c' eq).mono hS hε⟩).trans (h.trans hε)
  refine Level.reduce (Level.and generator obfuscator mono mono') (mono.and mono') (fun _ _ _ _ _ h hS hε =>
    (Law.pr_mono _ fun _ bad good => bad ⟨good.1.mono hε, good.2.mono hS hε⟩).trans (h.trans hε)) (c + 2 + 1) ?_
  filter_upwards [polynomial, Filter.eventually_ge_atTop 2] with n polynomial two S hS top ⟨generator, rare⟩
  rw [← Nat.cast_pow] at generator rare
  have bounds (w : Str (r n)) := losses (B := (I ⟨n, w⟩).bound e) (C := (n + (I ⟨n, w⟩).bound e + 2) ^ e') (S := S) (by omega)
    (Nat.pow_pos (by omega)) (by
      rw [pow_succ, pow_add]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul ((loss ⟨n, w⟩).trans (polynomial.trans (Nat.pow_le_pow_left hS c)))
        (by nlinarith))) top
  refine le_trans (Law.pr_mono _ fun w bad ⟨suffice, correct, hides⟩ => bad ?_)
    (rare.trans (one_div_natCast_le (by omega) (bounds 0).1))
  obtain ⟨-, size, error, advantage⟩ := bounds w
  obtain ⟨sized, parts_correct, parts_secure⟩ := parts _ suffice.large suffice.compressing
  obtain ⟨most_keys, cca⟩ := secure _ _ _ sized (parts_correct correct)
  exact ⟨most_keys.mono error, (cca S _ (parts_secure _ _ (Indist.mono generator size le_rfl)
    fun c c' eq => (hides c c' eq).mono size le_rfl)).mono le_rfl advantage⟩

end PathHiding
