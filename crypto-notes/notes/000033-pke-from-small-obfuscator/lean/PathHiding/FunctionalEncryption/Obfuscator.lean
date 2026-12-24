import PathHiding.FunctionalEncryption.Circuits
import PathHiding.FunctionalEncryption.Square
import PathHiding.Obfuscators.FromMaps
import Shared.Cryptography.Monotonic

/-!
# Functional encryption gives a compressing obfuscator

The square has `2 ^ (l / 2)` pieces, and each takes time polynomial in `l` and `s`. So it is SXiO with the exponent 1/2.
For `l = O(log s)` there are polynomially many keys and ciphertexts, which collusion resistance allows.
-/

noncomputable section
set_option synthInstance.maxSize 4096
namespace PathHiding
open Complexity Cryptography Filter Shared FunctionalEncryption

/-- For `a = (l, s)`, the messages and circuits of a square are written in polynomial time. -/
theorem FunctionalEncryption.exists_square :
    ∃ (τ : ℕ × ℕ → ℕ) (Q : ∀ a : ℕ × ℕ, Square a.1 a.2 (τ a)), PTime Coded.enc τ ∧ (∀ a, a.2 ≤ τ a) ∧
      PTime (ext Coded.enc fun a : ℕ × ℕ => Description a.1 a.2 × Side a.1) (fun p => (Q p.1).message p.2.1 p.2.2) ∧
      PTime (ext Coded.enc fun a : ℕ × ℕ => Side a.1 × Fin a.2) fun p => (Q p.1).circuit (p.2.1, p.2.2) := by
  have hl : PTime Coded.enc fun a : ℕ × ℕ => a.1 := PTime.self.fst
  have hs : PTime Coded.enc fun a : ℕ × ℕ => a.2 := PTime.self.snd
  obtain ⟨b, hb, pad⟩ := exists_padded_circuit (e := ext Coded.enc fun a : ℕ × ℕ => Side a.1 × Fin a.2)
    (fun p (m : Description p.1.1 p.1.2 × Side p.1.1) => Description.run m.1 (cell m.2 p.2.1) p.2.2)
    (by unfold cell; ptime) (by ptime)
  obtain ⟨b', hb', le⟩ := hb.exists_forall_le (by ptime)
  obtain ⟨τ, hτ, large⟩ := (hb'.add hs.pbound).exists_ptime
  obtain ⟨C, hC, run⟩ := pad (fun p => τ p.1) hτ.weaken fun p => (le p).trans ((Nat.le_add_right ..).trans (large p.1))
  exact ⟨τ, fun a => ⟨fun c x => Padding.write (τ a) (bits (c, x)), fun j => C ⟨a, j⟩, fun c x y i => run ⟨a, y, i⟩ (c, x)⟩,
    hτ, fun a => (Nat.le_add_left ..).trans (large a), by ptime, hC⟩

private theorem card_side_le (l : ℕ) : (Fintype.card (Side l) : ℝ) ≤ 2 ^ (1 / 2 * l : ℝ) * 2 := by
  have half : (2 * ((l + 1) / 2 : ℕ) : ℝ) ≤ l + 1 := by exact_mod_cast Nat.mul_div_le (l + 1) 2
  rw [← Real.rpow_add_one two_ne_zero, show (Fintype.card (Side l) : ℝ) = 2 ^ ((l + 1) / 2) by simp, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)

variable {L : Level} [L.IsStandard]

theorem FunctionalEncryptionExists.sxioExists (h : FunctionalEncryptionExists L) : SXiOExists L := by
  obtain ⟨mk, fk, ct, F, setup, keyGen, encrypt, decrypt, correct, secure⟩ := h
  obtain ⟨τ, Q, hτ, large, message, circuit⟩ := exists_square
  have hl : PTime Coded.enc fun a : ℕ × ℕ => a.1 := PTime.self.fst
  have hs : PTime Coded.enc fun a : ℕ × ℕ => a.2 := PTime.self.snd
  have hmk : PTime Coded.enc fun a => mk (τ a) := (setup.call hτ).length
  have hfk : PTime Coded.enc fun a => fk (τ a) := (keyGen.call₂ (x := fun _ _ => 0)
    (x' := fun _ => ⟨fun _ _ _ => 0, fun _ => .inr (.inl 0), fun _ => .inr (.inl 0), fun _ => .inr (.inl 0)⟩) hτ
    (by ptime) (by ptime)).length
  have hct : PTime Coded.enc fun a => ct (τ a) :=
    (encrypt.call₂ (x := fun _ _ => 0) (x' := fun _ _ => 0) hτ (by ptime) (by ptime)).length
  have sides : Listed tableBudget fun a => Side a.1 :=
    .cube (by have := tableBudget_inputs; ptime) (tableBudget_table.pbound.two_pow_of_le fun a => by omega)
  -- The obfuscator's circuit has one subcircuit for each piece.
  obtain ⟨r₀, r, t, w, obf, hr₀, hr, written, hw, size, samples⟩ := exists_circuit_of_pieces (e := Coded.enc)
    (fun a => (F (τ a)).setup) (fun a => (Q a).piece (F (τ a))) (setup.call hτ)
    (by unfold Square.piece; ptime [keyGen.call₂, encrypt.call₂]) tableBudget_self sides
    (by ptime) (by ptime) (by ptime) (by ptime) (by ptime)
  replace hl := tableBudget_inputs
  replace hs := tableBudget_gates
  replace hτ : PTime tableBudget fun a => τ a := hτ.pull (fun a => a) tableBudget_self
  replace hfk : PTime tableBudget fun a => fk (τ a) := hfk.pull (fun a => a) tableBudget_self
  replace hct : PTime tableBudget fun a => ct (τ a) := hct.pull (fun a => a) tableBudget_self
  refine ⟨1 / 2, by norm_num, ObfuscatorWithExponent.intro (by norm_num) obf (fun a => Square.eval (F (τ a))) (by ptime)
    (by ptime) written
    (by unfold Square.eval FunctionalEncryption.row FunctionalEncryption.column; ptime [decrypt.call₂])
    ((PBound.const 2).mul hw) (fun a => ?work) (fun a c ρ => ?correct) fun k => ?secure⟩
  case work =>
    refine (Nat.cast_le.2 (size a)).trans ?_
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (card_side_le a.1) (Nat.cast_nonneg _)
  case correct => exact (Q a).correct (correct _) c (by rw [Square.obf, ← samples]; exact mem_support_law.2 ⟨ρ, rfl⟩)
  case secure =>
    have all : L fun s S ε => ∀ l, (F (τ (l, s))).Secure S ε :=
      Level.forall_of_seq (I := fun _ => ℕ) (P := fun s l => (F (τ (l, s))).Secure)
        (fun l => Level.comp (k := fun s => τ (l s, s)) (c := 1) secure (by monotonic)
          (.of_forall fun s => by simpa using large (l s, s))) fun _ => by monotonic
    refine Level.of_reduces all <| .linear (t := fun s => (s ^ k + k) * (s + 1)) (by monotonic)
      (fun _ _ _ _ _ h hS hε l hl c c' same => (h l hl c c' same).mono hS hε) (.const 1)
      (((PolyBounded.id.pow k).add (.const k)).mul PolyBounded.id.succ) (.const 1) <|
        .of_forall fun s S ε _ h l few c c' same => ?_
    rw [samples (l, s), samples (l, s)]
    exact ((Q (l, s)).hides (h l) (Nat.le_add_left_of_le (Nat.mul_le_mul_right _
      ((Nat.pow_le_pow_right two_pos few).trans (two_pow_mul_log_le k s)))) same).mono (by omega) (by simp)

/-- The first half of the proof of Corollary 1.2. -/
theorem FunctionalEncryptionExists.compressingObfuscatorExists (h : FunctionalEncryptionExists L) :
    CompressingObfuscatorExists L := h.sxioExists.compressingObfuscatorExists

end PathHiding
