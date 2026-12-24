import LpnObfuscation.Cipher.Encryption
import LpnObfuscation.Cipher.Formulas

/-! # Shallow decryption (Lemma 10.1)

With few votes, decryption is shallow, but a long message may fail to decrypt as often as half of the time. More votes would
add depth. Instead the message is encrypted many times under independent secrets. The encrypting party can see the errors,
and adds to the key a unit vector that selects an attempt in which every majority is right. -/

noncomputable section
namespace LpnObfuscation
open Complexity Cryptography

variable {G : GateSet} {D M L ρ ν : ℕ} {μ : ℝ}

/-- A secret, and an encryption of `M` bits under it. -/
abbrev Attempt (D M ρ : ℕ) : Type := Str D × (Fin M → Ciphertext D ρ)

def attempt (D : ℕ) (μ : ℝ) (ρ : ℕ) (m : Str M) : Law (Attempt D M ρ) :=
  (unif (Str D)).bind fun σ => (Law.pi fun a => encrypt μ ρ σ (m a)).map (σ, ·)

def Attempt.Fails (t : Attempt D M ρ) (m : Str M) : Prop := ∃ a, decrypt t.1 (t.2 a) ≠ m a

/-- The key has a secret and a selecting bit for each attempt. -/
def decryptSelected (p : (Fin ν → Str D × F2) × (Fin ν → Ciphertext D ρ)) : F2 :=
  ∑ i, (p.1 i).2 * decrypt (p.1 i).1 (p.2 i)

/-- Unless all attempts fail, some key decrypts the whole message. -/
theorem exists_selecting_key (m : Str M) (t : Fin ν → Attempt D M ρ) :
    ∃ key, (∃ i, ¬(t i).Fails m) → ∀ a, decryptSelected (key, fun i => (t i).2 a) = m a := by
  by_cases h : ∃ i, ¬(t i).Fails m
  · obtain ⟨i, good⟩ := h
    exact ⟨fun i' => ((t i').1, if i' = i then 1 else 0), fun _ a => by
      simpa [decryptSelected] using not_not.1 fun wrong => good ⟨a, wrong⟩⟩
  · exact ⟨0, fun h' => absurd h' h⟩

/-- The inner product, the majority and the selection have depths 1, `ρ + 1` and 1. -/
theorem hasFormula_decryptSelected :
    HasFormula (decryptSelected (D := D) (ρ := ρ) (ν := ν)) (ν * (1 + 2 ^ (ρ + 3) ^ 2 * (2 * D + 2)) + 1) (ρ + 3) := by
  let X := (Fin ν → Str D × F2) × (Fin ν → Ciphertext D ρ)
  have input {f : X → F2} (d : ℕ) (h : IsProj f) : HasFormula f 1 d := (HasFormula.of_proj h).mono le_rfl d.zero_le
  have vote (i j) : HasFormula (fun p : X => (p.2 i j).2 + (p.2 i j).1 ⬝ᵥ (p.1 i).1) (2 * D + 2) 1 := by
    have term (k) : HasFormula (fun p : X => (p.2 i j).1 k * (p.1 i).1 k) 2 1 :=
      (input 0 (by unfold X; fun_prop)).mul (input 0 (by unfold X; fun_prop))
    exact ((input 1 (by unfold X; fun_prop)).add (HasFormula.sum .univ fun k _ => term k)).mono (by simp; omega) le_rfl
  have selected (i) : HasFormula (fun p : X => (p.1 i).2 * decrypt (p.1 i).1 (p.2 i)) _ _ :=
    (input _ (by unfold X; fun_prop)).mul (HasFormula.majority (ρ := ρ + 1) (vote i) (by simp [pow_succ']))
  exact (HasFormula.sum Finset.univ fun i _ => selected i).mono (by simp) (by omega)

/-- **Lemma 10.1.** LPN gives a shallow cipher for messages of `2 ^ a` bits. The number of votes does not depend on the
level `L`. -/
theorem shallow_cipher_of_lpn {a x ℓ w W : ℕ} (h : LpnHardWith G D (2 ^ (a + ρ + 1)) μ (L + 1 + ℓ)) (hD : D ≤ 2 ^ x)
    (hL : L + 1 ≤ 2 ^ ℓ) (correct : DecryptsWell μ ρ (1 + a)) (size : ℓ + (ρ + 3) ^ 2 + x + 3 ≤ w) (depth : ρ + 3 ≤ W) :
    HasShallowCipher G (2 ^ a) (2 ^ w) W L := by
  choose key selects using exists_selecting_key (D := D) (M := 2 ^ a) (ρ := ρ) (ν := 2 ^ ℓ)
  -- A uniform message, and `2 ^ ℓ` attempts to encrypt it.
  let coins := (unif (Str (2 ^ a))).bind fun m => ((attempt D μ ρ m).iid (Fin (2 ^ ℓ))).map (m, ·)
  have hidden : LooksUniform G (L + 1) (coins.map fun (m, t) => (fun a i => (t i).2 a, m)) := by
    have one (m : Str (2 ^ a)) : LooksUniform G (L + 1 + ℓ) ((attempt D μ ρ m).map Prod.snd) :=
      h.encrypts_own_key (message := fun a _ => m a) (le_of_eq (by simp; ring)) fun a => ⟨0, m a, by simp⟩
    have all (m : Str (2 ^ a)) := ((one m).iid (Fin (2 ^ ℓ)) (by simp) le_rfl).map (f := fun c a i => c i a)
      (by fun_prop) (law_bijective (Equiv.piComm _).bijective)
    rw [LooksUniform, ← law_id, law_prod', Law.bind_map]
    refine IndistWith.bind _ fun m => ?_
    have := IndistWith.map_proj (all m) (f := (·, m)) (by fun_prop)
    rwa [Law.iid, Law.pi_map] at this
  have rare : (coins.pr fun (m, t) => ∀ i, (t i).Fails m) ≤ 1 / 2 ^ (L + 1) := by
    rw [Law.pr_bind]
    refine Law.ex_le_const _ fun m => ?_
    have one : (attempt D μ ρ m).pr (·.Fails m) ≤ 1 / 2 ^ 1 := by
      rw [attempt, Law.pr_bind]
      exact Law.ex_le_const _ fun σ => (Law.pr_map ..).trans_le (correct.all (by simp) σ m)
    rw [Law.pr_map]
    calc (((attempt D μ ρ m).iid (Fin (2 ^ ℓ))).pr fun t => ∀ i, (t i).Fails m)
        = (attempt D μ ρ m).pr (·.Fails m) ^ Fintype.card (Fin (2 ^ ℓ)) := (attempt D μ ρ m).pr_iid_forall (·.Fails m)
      _ ≤ (1 / 2 ^ 1) ^ Fintype.card (Fin (2 ^ ℓ)) := pow_le_pow_left₀ (Law.pr_nonneg ..) one _
      _ ≤ _ := by rw [pow_one, one_div_pow, Fintype.card_fin]; exact inv_two_pow_le hL
  have room : 2 ^ ℓ * (2 ^ (ρ + 3) ^ 2 * (8 * 2 ^ x)) ≤ 2 ^ w := le_trans (le_of_eq (by ring)) (two_pow_le size)
  have votes : 2 * 2 ^ ρ ≤ 2 ^ (ρ + 3) ^ 2 := by rw [← pow_succ']; exact two_pow_le (by nlinarith)
  have := Nat.two_pow_pos x
  have := Nat.two_pow_pos ((ρ + 3) ^ 2)
  refine ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, decryptSelected, coins.map fun (m, t) => (key m t, fun a i => (t i).2 a), le_trans ?_ room,
    hasFormula_decryptSelected.mono (le_trans ?_ room) depth, ?_⟩
  · simp only [len_fun, len_prod, len_F2, Fintype.card_fin, mul_one, ← mul_add]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  · exact Nat.mul_lt_mul_of_pos_left (by nlinarith) (Nat.two_pow_pos ℓ)
  · rw [Law.map_map]
    refine hidden.of_rarely_ne ((Law.pr_mono _ fun (m, t) differs i => ?_).trans rare)
    by_contra good
    exact differs (Prod.ext rfl (funext (selects m t ⟨i, good⟩)))

end LpnObfuscation
