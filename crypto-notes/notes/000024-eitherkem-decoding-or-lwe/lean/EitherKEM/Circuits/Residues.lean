import EitherKEM.Circuits.Numbers
import EitherKEM.Definitions.LWEComponent
/-!
# Arithmetic modulo 8191

Since 2^13 is 1 modulo 8191, a number is reduced by adding up its groups of 13 digits. An inner product is computed
in the natural numbers and reduced at the end.
-/
noncomputable section
namespace EitherKEM
open Matrix Circuits
open Complexity hiding Bits
open ShannonKEM (Bits)
open OneInstance (Zq)
variable {α ι : Type} [Wired α] {b n s t : ℕ} {f : α → ℕ} {v w : α → Zq}

/-! ## The digits of a residue -/

private theorem thirteen_digits : Nat.clog 2 8191 = 13 := by decide +kernel

@[simp] theorem len_residue : len Zq = 13 := (Nat.card_fin _).trans thirteen_digits

theorem bit_residue (i : Fin (Nat.clog 2 8191)) (x : Zq) : bit (α := Zq) i x = binDigit x.val i := by
  show ((x.val / 2 ^ i.val : ℕ) : F2) = binDigit x.val i.val
  rw [binDigit, Nat.testBit_eq_decide_div_mod_eq, ← ZMod.natCast_mod]
  rcases Nat.mod_two_eq_zero_or_one (x.val / 2 ^ i.val) with h | h <;> simp [h]

theorem isProj_digit (i : Fin 13) : IsProj fun x : Zq => binDigit x.val i := by
  have wire := IsProj.bit (α := Zq) (β := Zq) (i.cast thirteen_digits.symm) IsProj.id
  rwa [funext (bit_residue (i.cast thirteen_digits.symm))] at wire

@[fun_prop] theorem isProj_pack [Finite ι] {y : α → ι → Zq} (h : IsProj y) : IsProj fun x => pack (y x) :=
  IsProj.pi (f := fun x => pack (y x)) fun (i, b) => (isProj_digit b).comp (isProj_at h i)

namespace Circuits.HasNumber

theorem val (h : HasCirc v s) : HasNumber 13 (fun x => (v x).val) s :=
  ⟨fun x => (v x).val_lt.trans (by decide), (IsProj.pi (f := fun x : Zq => bin 13 x.val) isProj_digit).comp_circ h⟩

theorem of_val (h : HasNumber 13 (fun x => (v x).val) s) : HasCirc v s := by
  obtain ⟨n, few, wires, gates, output⟩ := h.circuit
  refine ⟨n, few, wires, gates, fun (i : Fin (Nat.clog 2 8191)) => ?_⟩
  rw [funext fun x => bit_residue i (v x)]
  exact output ⟨i.cast thirteen_digits, ()⟩

/-! ## Reduction -/

/-- Below twice the modulus, one adder finds out whether to subtract it, and another does so. -/
theorem reduce (h : HasNumber 14 f s) (small : ∀ x, f x < 2 * 8191) : HasCirc (fun x => (f x : Zq)) (s + 140) := by
  have stored : HasNumber 14 (fun y : α × (Fin 14 → F2) => num y.2) 0 := wires IsProj.id.snd
  have carry := (stored.add (const (c := 1) (by decide))).div_pow 13 14
  refine of_val ((share h.circuit ((stored.add carry).mod_pow 13)).weaken le_rfl (by omega) fun x => ?_)
  have := small x
  simp only [h.num_bin, ZMod.val_natCast]
  by_cases f x < 8191 <;> omega

theorem residue (h : HasNumber 13 f s) : HasCirc (fun x => (f x : Zq)) (s + 140) :=
  (h.widen 14).reduce fun x => (h.lt x).trans (by decide)

end Circuits.HasNumber

theorem hasCirc_unpack [Fintype ι] : HasCirc (unpack : Bits (ι × Fin 13) → ι → Zq) (Fintype.card ι * 2 ^ 8) :=
  .pi_const fun i => (HasNumber.wires (isProj_comp IsProj.id (Prod.mk i))).residue.mono (by decide)

theorem hasCirc_add_residues : HasCirc (fun p : Zq × Zq => p.1 + p.2) (2 ^ 8) := by
  have both := IsProj.id (α := Zq × Zq)
  have total := (HasNumber.val (both.fst.hasCirc (s := 0))).add (HasNumber.val (both.snd.hasCirc (s := 0)))
  exact ((total.reduce fun p => by have := p.1.val_lt; have := p.2.val_lt; omega).mono (by decide)).congr
    fun p => by simp only [Nat.cast_add, ZMod.natCast_zmod_val]

theorem hasCirc_residue_add (hv : HasCirc v s) (hw : HasCirc w t) : HasCirc (fun x => v x + w x) (s + t + 2 ^ 8) :=
  hasCirc_add_residues.comp₂ (φ := (· + ·)) hv hw

theorem Circuits.HasNumber.fold (h : HasNumber 39 f s) : HasCirc (fun x => (f x : Zq)) (s + 1000) := by
  have stored : HasNumber 39 (fun y : Fin 39 → F2 => num y) 0 := .wires IsProj.id
  have groups := hasCirc_residue_add (stored.mod_pow 13).residue
    (hasCirc_residue_add ((stored.div_pow 13 26).mod_pow 13).residue (stored.div_pow 26 13).residue)
  refine (h.apply (fun a => (a : Zq)) (groups.congr fun y => ?_)).mono (by omega)
  have split (a : ℕ) : (a : Zq) = (a % 2 ^ 13 : ℕ) + (a / 2 ^ 13 : ℕ) := by
    conv_lhs => rw [← Nat.mod_add_div a (2 ^ 13)]
    rw [Nat.cast_add, Nat.cast_mul, show ((2 ^ 13 : ℕ) : Zq) = 1 by decide +kernel, one_mul]
  rw [split (num y), split (num y / 2 ^ 13), Nat.div_div_eq_div_mul, ← Nat.pow_add]

/-! ## Inner products -/

theorem hasCirc_dotProduct (few : n ≤ 2 ^ 13) {a b : α → Fin n → Zq} (ha : IsProj a) (hb : IsProj b) :
    HasCirc (fun x => a x ⬝ᵥ b x) (n * 1222 + 1000) := by
  have term (i : Fin n) :=
    (HasNumber.val ((isProj_at ha i).hasCirc (s := 0))).mul (HasNumber.val ((isProj_at hb i).hasCirc (s := 0)))
  exact ((HasNumber.sum term 13 (by rwa [Fintype.card_fin])).fold.mono (by rw [Fintype.card_fin])).congr fun x => by
    simp only [dotProduct, Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val]

theorem hasCirc_add_dotProduct (few : n ≤ 2 ^ 13) {a b : α → Fin n → Zq} (hv : IsProj v) (ha : IsProj a)
    (hb : IsProj b) : HasCirc (fun x => v x + a x ⬝ᵥ b x) (n * 1222 + 2000) :=
  (hasCirc_residue_add (hv.hasCirc (s := 0)) (hasCirc_dotProduct few ha hb)).mono (by omega)

end EitherKEM
