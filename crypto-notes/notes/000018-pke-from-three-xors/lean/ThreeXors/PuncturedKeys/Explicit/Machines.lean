import ThreeXors.PuncturedKeys.Explicit.Schemes
import ThreeXors.PuncturedKeys.OnStrings
import ThreeXors.PuncturedKeys.Packaging
import ThreeXors.GeneralTheorem.ExplicitTree.EncryptionByMachines

/-! # One machine for all settings

The keys, coins and ciphertexts are padded to one length 2^(a n), as in Theorem 29.11, and each of the three algorithms
is run by one machine. This costs O(n) levels of security. Only other papers need this file. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096

namespace Generic
open ThreeXors Classical

/-- `Encrypts`, for schemes that also have punctured keys. -/
def EncryptsWithPuncturedKeys {ι : Type} (Ok : ι → Prop) (args : ι → List Nat) (a₀ : Nat) (n m : ι → Nat)
    (H : ι → Nat → Prop) :
    Prop := ∃ S : ι → Scheme,
  Runs Ok args n (fun i => (S i).key) ∧ Runs Ok args n (fun i => (S i).enc) ∧ Runs Ok args n (fun i => (S i).dec) ∧
  ∀ i, Ok i →
    (∀ b ∈ [(S i).coins, (S i).keyLen, (S i).encCoins, (S i).ctLen], b = 2 ^ (a₀ * n i)) ∧
    AgainstGates.Correct (S i) (2 ^ 2 ^ m i) ∧
    ∀ β, H i β → (S i).CCA (2 ^ β) ∧ AgainstGates.PuncturedFor @Local.Fools (S i) (2 ^ β)

end Generic

namespace Pke.GeneralProof
open Pke.Cca Pke.Keys Pke.IndependentFactors Pke.WeakPrfs.Lin Unif Pke.Schemes

variable {ι : Type} {Ok : ι → Prop} {args : ι → List ℕ} {n m : ι → ℕ} {H : ι → ℕ → Prop} {k : ℕ}

/-- Each map of a polynomial-time family with the lengths 2^(a n) is computed by one machine in time 2^O(n). -/
theorem scheme_runs {a : ℕ} (ha : 2 ≤ a) (small : ∀ i, Ok i → 0 < n i ∧ (args i).length = k ∧ ∀ x ∈ args i, x ≤ 2 ^ n i)
    {F : ∀ i, System (V (2 ^ (a * n i))) (V (2 ^ (a * n i))) (V (2 ^ (a * n i))) F2 (V (2 ^ (a * n i)))}
    (computed : UCca (inp Ok args n) fun i => F i.1) :
    Generic.Runs Ok args n (fun i => (F i).scheme.key) ∧ Generic.Runs Ok args n (fun i => (F i).scheme.enc) ∧
      Generic.Runs Ok args n fun i => (F i).scheme.dec := by
  obtain ⟨hB, -, -, -, key, encrypt, decrypt⟩ := computed
  have short (i) : 0 < 2 ^ (a * n i) ∧ 4 * 2 ^ (a * n i) ≤ 2 ^ (a * (n i + 1)) := ⟨Nat.two_pow_pos _, four_le ha⟩
  refine ⟨runs_of_ptime (a := fun i => 2 ^ (a * n i)) (a₀ := a) (by omega) small
      (fun i _ => by have := short i; omega) hB key,
    runs_of_ptime (a := fun i => 2 ^ (a * n i) + 1 + 2 ^ (a * n i)) (a₀ := a) (by omega) small
      (fun i _ => by have := short i; omega) hB ?_,
    runs_of_ptime (a := fun i => 2 ^ (a * n i) + 2 ^ (a * n i)) (b := fun _ => 1 + 1) (a₀ := a) (by omega) small
      (fun i _ => by have := short i; omega) (.const _) ?_⟩
  · change PTime (ext (inp Ok args n) fun i => V (2 ^ (a * n i.1) + 1 + 2 ^ (a * n i.1))) fun p =>
      (F p.1.1).enc (left (left p.2)) (right (left p.2) 0) (right p.2)
    ptime
  · change PTime (ext (inp Ok args n) fun i => V (2 ^ (a * n i.1) + 2 ^ (a * n i.1))) fun p =>
      Fin.append (fun _ : Fin 1 => ((F p.1.1).dec (left p.2) (right p.2)).1)
        fun _ : Fin 1 => ((F p.1.1).dec (left p.2) (right p.2)).2
    ptime

/-- Both notions of security are preserved when the arguments of each map are joined into one string. -/
theorem scheme_is_secure {B S s : ℕ} {E : System (V B) (V B) (V B) F2 (V B)} (correct : E.Correct (1 / S))
    (secure : E.Secure S (1 / S)) (punctured : E.Punctured s (1 / S)) (room : S * (B + B + 1) ≤ s) :
    E.scheme.CCA S ∧ ThreeXors.AgainstGates.PuncturedFor @Local.Fools E.scheme S :=
  ⟨ThreeXors.Bridge.cca (constantStringEncryption E) 0 S ⟨onStrings_correct _ _ _ _ _ _ correct,
    onStrings_secure _ _ _ _ _ _ (.refl _) ⟨IsProj.pi fun _ => .id, IsProj.apply _, by simp⟩ (.refl _) secure⟩,
    punctured.scheme room le_rfl⟩

/-- A family of schemes with both notions can be padded to the length 2^(a n), for every large a. This costs (2a + 6) n
levels. -/
theorem SchemesWith.encrypts (small : ∀ i, Ok i → 0 < n i ∧ (args i).length = k ∧ ∀ x ∈ args i, x ≤ 2 ^ n i)
    (h : SchemesWith (Notion.secure.and Notion.punctured) (inp Ok args n) (fun i => m i.1) fun i => H i.1) :
    ∃ c, ∀ a ≥ c, Generic.EncryptsWithPuncturedKeys Ok args a n m fun i β =>
      β + (2 * a + 6) * n i ≤ 2 ^ m i ∧ H i (β + (2 * a + 6) * n i) := by
  obtain ⟨ω, κ, r, c, E, time, good⟩ := h
  -- All lengths are at most 2^(a₁ n), so for every larger a they can be padded to 2^(a n).
  obtain ⟨a₁, long⟩ :=
    exists_le_two_pow_of_pbound small (((time.secret.addNat time.key_len).addNat time.coins).addNat time.text).pbound
  refine ⟨a₁ + 2, fun a ha => ?_⟩
  have hB : PTime (inp Ok args n) fun i => 2 ^ (a * n i.1) :=
    (show PTime (inp Ok args n) fun i => 2 ^ n i.1 from PTree.self.snd).two_pow_mul a
  obtain ⟨E', computed, padded⟩ := (Notion.secure.and Notion.punctured).exists_pad time hB (long a (by omega))
  -- For the indices that are not admissible, any scheme will do.
  obtain ⟨F, rfl⟩ := exists_extension_to_all_indices
    (β := fun i => System (V (2 ^ (a * n i))) (V (2 ^ (a * n i))) (V (2 ^ (a * n i))) F2 (V (2 ^ (a * n i))))
    (fun _ => ⟨0, 0, 0⟩) E'
  obtain ⟨key, encrypt, decrypt⟩ := scheme_runs (F := F) (by omega) small computed
  refine ⟨fun i => (F i).scheme, key, encrypt, decrypt, fun i ok => ?_⟩
  have correct : (F i).Correct (lv (2 ^ m i)) := (padded ⟨i, ok⟩).1 _ (good ⟨i, ok⟩).1
  refine ⟨fun b hb => ?_, correct.scheme, fun β ⟨level, hyp⟩ => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> rfl
  -- Attackers may be larger than 2^β by the length of a key and a ciphertext. Padding costs this factor once more.
  have one := Nat.two_pow_pos (a * n i)
  have holds (S : ℕ) (hS : S ≤ 2 ^ (β + (a * n i + 2))) : (F i).Secure S (lv β) ∧ (F i).Punctured S (lv β) := by
    refine (Notion.secure.and Notion.punctured).mono ((padded ⟨i, ok⟩).2 _ S _ ((good ⟨i, ok⟩).2 _ level hyp) ?_)
      (lv_le (Nat.le_add_right ..))
    have := Nat.two_pow_pos (β + (a * n i + 2))
    have := (small i ok).1
    refine (Nat.mul_le_mul (show _ ≤ 2 ^ (β + (a * n i + 2) + 1) by rw [pow_succ]; omega)
      (show _ ≤ 2 ^ (a * n i + 3) by rw [pow_add]; dsimp only; omega)).trans ?_
    rw [← pow_add, add_mul, mul_assoc]
    exact Nat.pow_le_pow_right two_pos (by omega)
  refine scheme_is_secure (correct.trans (lv_le (by omega))) (holds _ (Nat.pow_le_pow_right two_pos (by omega))).1
    (holds _ le_rfl).2 ?_
  rw [pow_add 2 β, pow_add 2 _ 2]
  exact Nat.mul_le_mul_left _ (by omega)

end Pke.GeneralProof
