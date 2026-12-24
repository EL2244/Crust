import OwnKey.Background.Counters
import OwnKey.Background.Depth
import Shared.Probability.Part

/-! # The hash function of free-XOR garbling, in counter mode

Use x ↦ H(x ⊕ k) as the cipher. Unless two counters collide, the encrypted blocks are labels H(x ⊕ k) ⊕ bk at distinct
points x, each XORed with a fixed block. So the answers of both oracles look uniform. -/

noncomputable section
namespace OwnKey
open Complexity Cryptography

variable {n d S T Z : ℕ} {ι : Type} [Fintype ι] {H : Str n → Str n}

/-- The keyed function x ↦ H(x ⊕ k), whose key is one block. -/
def hashCipher (H : Str n → Str n) (k : Key 1 n) (x : Str n) : Str n := H (x + k 0)

theorem hasCirc_hashCipher (size : HasCirc H T) : HasCirc (Function.uncurry (hashCipher H)) (T + n) := by
  have input := IsProj.id (α := Key 1 n × Str n)
  have key := (IsProj.apply 0).comp input.fst
  exact (size.comp (input.snd.wiring.add key.wiring)).mono (by simp)

theorem hasDepth_hashCipher {j : Fin n} (shallow : HasDepth (fun x => H x j) d) (k : Key 1 n) :
    HasDepth (fun x => hashCipher H k x j) (1 + d) :=
  shallow.comp (G := fun x => x + k 0) fun i => .gate (· + ·) (.input i) (.const (k 0 i))

namespace CircularCorrelationRobust

/-- The assumption, for blocks that are indexed by any finite set. -/
theorem labels_look_uniform (robust : CircularCorrelationRobust H Z) (few : Fintype.card ι ≤ Z) {x : ι → Str n}
    (distinct : Function.Injective x) (b : ι → F2) :
    (law fun (k : Key 1 n) i => hashCipher H k (x i) + b i • k 0) ≈[Z, 1 / Z] unif _ := by
  have number := Fintype.equivFin ι
  have numbered := Indist.map_proj (f := fun y i => y (number i))
    (robust _ few (x ∘ number.symm) (b ∘ number.symm) (distinct.comp number.symm.injective)) (by fun_prop)
  rw [unif_map, law_restrict number.injective, law_map, ← law_comp (law_apply (K := fun _ => Str n) (0 : Fin 1))]
    at numbered
  simpa only [hashCipher, Function.comp_apply, Equiv.symm_apply_apply] using numbered

/-- Ciphertexts look uniform if each block of the messages is a fixed block, or a fixed block XORed with the key. -/
theorem ciphertexts_look_uniform (robust : CircularCorrelationRobust H Z) (Q : ι → Query 1 n)
    (few : ∑ i, (Q i).length ≤ Z) (message : Key 1 n → (i : ι) → Fin (Q i).length → Str n)
    (form : ∀ i p, ∃ (b : F2) (w : Str n), ∀ k, message k i p = b • k 0 + w) :
    ((unif _).bind fun k => law fun (r : ι → Str n) i => counterMode (hashCipher H k) (message k i) (r i))
      ≈[Z, 1 / Z + ((∑ i, (Q i).length : ℕ) : ℝ) ^ 2 / 2 ^ n]
      (unif (ι → Str n)).bind fun r => law fun (y : (Σ i, Fin (Q i).length) → Str n) i => (r i, fun p => y ⟨i, p⟩) := by
  choose b w form using form
  rw [← law_prod fun p : Key 1 n × (ι → Str n) => fun i => counterMode (hashCipher H p.1) (message p.1 i) (p.2 i),
    law_prod']
  refine (Indist.bind_bad (ε := 1 / Z) _ (by positivity) fun r distinct => ?_).mono le_rfl
    (add_le_add le_rfl (pr_counters_collide Q))
  have labels := robust.labels_look_uniform (by simpa using few) (not_not.1 distinct) fun p => b p.1 p.2
  simp only [counterMode, form, ← add_assoc]
  rw [← law_comp (law_add_right fun p : Σ i, Fin (Q i).length => w p.1 p.2)]
  exact labels.map_shift (f := fun y i => (r i, fun p => y ⟨i, p⟩ + w i p)) (by fun_prop)

/-- The cipher is circular secure below the birthday bound. -/
theorem circularSecure (robust : CircularCorrelationRobust H Z) (pos : 0 < n) (le : S ≤ Z) (large : 12 ≤ Z)
    (birthday : 12 * S ^ 2 ≤ 2 ^ n) : CircularSecure (hashCipher H) S (1 / 3) := by
  intro q Q S' fits
  have blocks : ∑ i, (Q i).length ≤ S := (few_blocks one_pos pos (by omega)).trans_eq (one_mul S)
  have real := robust.ciphertexts_look_uniform Q (blocks.trans le) (fun k i => (Q i).plaintext k) fun i =>
    match Q i with
    | .message _ w => fun p => ⟨0, w p, fun _ => by simp [Query.plaintext]⟩
    | .key => fun p : Fin 1 => ⟨1, 0, fun k => by rw [one_smul, add_zero]; exact congrArg k (Subsingleton.elim p 0)⟩
  have ideal := robust.ciphertexts_look_uniform Q (blocks.trans le) (fun _ _ => 0) fun _ _ => ⟨0, 0, by simp⟩
  refine (real.trans ideal.symm).mono (by omega) ?_
  have advantage : 1 / (Z : ℝ) ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast large)
  have collision : ((∑ i, (Q i).length : ℕ) : ℝ) ^ 2 / 2 ^ n ≤ 1 / 12 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm]
    exact_mod_cast (Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left blocks 2)).trans birthday
  linarith

end CircularCorrelationRobust
end OwnKey
