import TweakableRounds.OneBlock.Networks
import TweakableRounds.SecretKeys.Programs

/-! # The cascade as a network whose neighbouring layers share a key -/

noncomputable section
namespace TweakableRounds
open Cryptography Equiv Function

variable {Tw : Type} {r n : ℕ} {δ : ℝ} {H : Law (Tw → Str n)}

/-- The hash function of round `i`, in the paper's numbering: h₁, …, hᵣ are the key, and h₀ = hᵣ₊₁ = 0. -/
def roundHash (h : Fin r → Tw → Str n) : ℕ → Tw → Str n
  | 0 => 0
  | i + 1 => if lt : i < r then h ⟨i, lt⟩ else 0

/-- Layer `i` adds hᵢ(t) and hᵢ₊₁(t). -/
def cascadeLayers (h : Fin r → Tw → Str n) (i : Fin (r + 1)) : Layer Tw (Str n) 1 :=
  fun t => blockwise (Equiv.addRight (roundHash h i t + roundHash h (i + 1) t))

theorem network_cascadeLayers (h : Fin r → Tw → Str n) (S : Fin r → Perm (Str n)) (t : Tw) :
    network (cascadeLayers h) S t = blockwise (cascade h S t) := by
  rw [network_regroup (fun i => Equiv.addRight (roundHash h (i + 1) t)) (fun i => Equiv.addRight (roundHash h i t))
    (T := cascadeLayers h) (t := t) fun i => by simp [cascadeLayers]]
  exact congrArg blockwise (Equiv.ext fun x => by simp [roundHash, cascade])

private theorem roundHash_update (h : Fin r → Tw → Str n) (k : Fin r) (g : Tw → Str n) (i : ℕ) :
    roundHash (update h k g) i = if i = k + 1 then g else roundHash h i := by
  cases i <;> simp only [roundHash, update_apply, Fin.ext_iff] <;> grind

/-- Adding a hash of the tweak is a universal layer, whatever fixed function of the tweak is added with it. -/
theorem universal_add_hash (xor : XorUniversal δ H) (uniform : AlmostUniform δ H) (g : Tw → Str n) :
    Universal δ (H.map fun h t => blockwise (w := 1) (Equiv.addRight (g t + h t))) := by
  refine universal_one_block (fun t x t' x' ne => ?_) fun t x c => (H.pr_mono fun h e => ?_).trans (uniform t (c - x - g t))
  · by_cases tweak : t = t'
    · exact (H.pr_mono fun h e => by simp_all).trans (uniform t 0)
    · refine (H.pr_mono fun h (e : x + (g t + h t) = x' + (g t' + h t')) => ?_).trans (xor t t' (x' + g t' - (x + g t)) tweak)
      rw [← ZModModule.sub_eq_add]
      linear_combination e
  · simp [← e, sub_sub]

/-- The layers before layer `i` do not involve hᵢ₊₁. -/
theorem forward_cascadeLayers (xor : XorUniversal δ H) (uniform : AlmostUniform δ H) :
    Forward δ ((H.iid (Fin r)).map cascadeLayers) := fun i hi => by
  refine universalGiven_map.2 (universalGiven_pi ⟨i, hi⟩ (fun h g => funext fun ⟨k, (before : k.val < i)⟩ => ?_) fun h => ?_) <;>
    unfold cascadeLayers
  · rw [roundHash_update, roundHash_update, ite_eq_right (by simp only; omega), ite_eq_right (by simp only; omega)]
  · simpa [roundHash_update] using universal_add_hash xor uniform (roundHash h i)

/-- Only layer `i` and the one before it involve hᵢ. -/
theorem backward_cascadeLayers (xor : XorUniversal δ H) (uniform : AlmostUniform δ H) :
    Backward δ ((H.iid (Fin r)).map cascadeLayers) := fun i hi => by
  cases i using Fin.cases with
  | zero => simp at hi
  | succ i =>
    refine universalGiven_map.2 (universalGiven_pi i (fun h g => funext fun ⟨k, other⟩ => ?_) fun h => ?_) <;>
      unfold cascadeLayers
    · rw [Fin.val_succ] at other
      rw [roundHash_update, roundHash_update, ite_eq_right (by simp only; omega), ite_eq_right (by simp only; omega)]
    · have inverse (c : Str n) : (blockwise (w := 1) (Equiv.addRight c)).symm = blockwise (Equiv.addRight c) :=
        congrArg blockwise (addRight_symm_str c)
      simpa [roundHash_update, ↓inverse, add_comm (G := Str n)] using universal_add_hash xor uniform (roundHash h (i + 1 + 1))

/-! ## Secret S-boxes need no uniformity -/

/-- The family of the functions `h ⊕ c`, for a uniform block `c`. -/
def shifted (H : Law (Tw → Str n)) : Law (Tw → Str n) := H.bind fun h => (unif (Str n)).map fun c t => h t + c

theorem XorUniversal.shifted (xor : XorUniversal δ H) : XorUniversal δ (shifted H) := fun t t' c ne => by
  have cancel (x y c : Str n) : x + c + (y + c) = x + y := by rw [add_comm y, ZModModule.add_add_add_cancel]
  refine le_of_eq_of_le (H.ex_congr fun h => ?_) (xor t t' c ne)
  simp [cancel]

theorem almostUniform_shifted (H : Law (Tw → Str n)) (hδ : 1 / 2 ^ n ≤ δ) : AlmostUniform δ (shifted H) := fun t c =>
  H.ex_le_const fun h => (pr_eq_of_unif (law_add_left (h t)) c).trans_le (by simpa using hδ)

/-- Uniform S-boxes absorb the shifts. -/
theorem withBlockCipher_shifted (H : Law (Tw → Str n)) :
    withBlockCipher ((shifted H).iid (Fin r)) cascade (unif _) = withBlockCipher (H.iid (Fin r)) cascade (unif _) := by
  ext φ
  simp only [withBlockCipher, ← unif_fun]
  simp only [shifted, Law.iid, Law.pi_bind, Law.pi_map, Law.bind_eq, Law.pure_eq, Law.ex_bind, Law.ex_map, Law.ex_pure]
  refine Law.ex_congr _ fun h => (Law.ex_congr _ fun c => ?_).trans (Law.ex_const _ _)
  rw [← ex_unif_equiv (piCongrRight fun i =>
    (Equiv.mulLeft (Equiv.addRight (c i))).trans (Equiv.mulRight (Equiv.addRight (c i)))) fun S => φ (access (cascade h S))]
  refine Law.ex_congr _ fun S => congrArg (φ <| access ·)
    (funext fun t => congrArg inOrder (funext fun i => Equiv.ext fun x => ?_))
  show S i (x + (h i t + c i)) + (h i t + c i) = S i (x + h i t + c i) + c i + h i t
  rw [add_assoc x, add_assoc, add_comm (c i)]

end TweakableRounds
