import PathHiding.FunctionalEncryption.Basic
import Shared.Cryptography.Monotonic
import Shared.Cryptography.OneWay.Sources

/-!
# Functional encryption gives a one-way function

Publish a string that is longer than the master key, together with an encryption of each of its bits. That looks the same
as the string with encryptions of zeros. But in the first case some master key decrypts the ciphertexts to the string, and
in the second there is usually none. So the map from the coins to what is published is hard to invert.
-/

noncomputable section
namespace PathHiding
open Complexity Cryptography Filter Shared

namespace FunctionalEncryption
variable {τ n q : ℕ} {ε : ℝ} {MK FK C : Type} (F : FunctionalEncryption τ MK FK C)

/-- An encryption of each bit of `x`, under one random master key. -/
def encryptBits (x : Str n) : Law (Fin n → C) := F.setup.bind fun k => Law.pi fun j => F.enc k fun _ => x j

/-- A uniform string, with encryptions of its bits. -/
def withOwnBits (n : ℕ) : Law (Str n × (Fin n → C)) :=
  (unif (Str n)).bind fun x => (F.encryptBits x).map fun c => (x, c)

/-- A uniform string, with encryptions of zeros. -/
def withZeros (n : ℕ) : Law (Str n × (Fin n → C)) := (unif (Str n)).prod (F.encryptBits fun _ => 0)

variable {F}

theorem Secure.withOwnBits [Bits FK] [Bits C] (h : F.Secure q ε) (few : n ≤ q) : F.withOwnBits n ≈[q, ε] F.withZeros n := by
  have hidden (x x' : Str n) : F.encryptBits x ≈[q, ε] F.encryptBits x' := by
    simpa only [view, encryptBits, Law.bind_map, Law.prod_map_snd] using
      (h 0 q.zero_le n few Fin.elim0 (fun j _ => x j) (fun j _ => x' j) fun i => i.elim0).map_proj
        (f := Prod.snd) IsProj.id.snd
  exact Indist.bind _ fun x => (hidden x _).map_proj ((IsProj.const x).prodMk IsProj.id)

/-- The master key determines the bit in a ciphertext, since it yields a functional key for the first bit. -/
theorem Correct.exists_reader (h : F.Correct) (pos : 0 < τ) :
    ∃ read : MK → C → F2, ∀ k ∈ F.setup.support, ∀ b, ∀ c ∈ (F.enc k fun _ => b).support, read k c = b := by
  let first : Gates (Fin τ) Unit τ := ⟨fun _ _ _ => 0, fun _ => .inr (.inl 0), fun _ => .inr (.inl 0), fun _ => .inl ⟨0, pos⟩⟩
  choose key issued using fun k => (F.keyGen k first).support_nonempty
  exact ⟨fun k => F.dec (key k), fun k hk b c hc => h k hk first (fun _ => b) _ (issued k) c hc⟩

theorem Correct.far [Fintype MK] (h : F.Correct) (pos : 0 < τ) (long : Fintype.card MK * 2 = 2 ^ n) :
    1 / 2 ≤ statDist (F.withOwnBits n) (F.withZeros n) := by
  obtain ⟨read, reads⟩ := h.exists_reader pos
  let explained (p : Str n × (Fin n → C)) : Prop := ∃ k, p.1 = fun j => read k (p.2 j)
  have always : (F.withOwnBits n).pr explained = 1 := Law.pr_eq_one_iff.2 fun p hp => by
    obtain ⟨x, -, hp⟩ := Law.mem_support_bind.1 hp
    obtain ⟨c, hc, rfl⟩ := Law.mem_support_map.1 hp
    obtain ⟨k, hk, hc⟩ := Law.mem_support_bind.1 hc
    exact ⟨k, funext fun j => (reads k hk _ _ (Law.mem_support_pi.1 hc j)).symm⟩
  have seldom : (F.withZeros n).pr explained ≤ Fintype.card MK * (1 / Fintype.card (Str n)) := by
    rw [withZeros, Law.pr_prod']
    exact Law.ex_le_const _ fun c => Law.pr_exists_le_card_mul_const _ fun k => (pr_unif_eq fun j => read k (c j)).le
  have half : (Fintype.card MK : ℝ) * (1 / Fintype.card (Str n)) = 1 / 2 := by
    rw [mul_one_div, div_eq_div_iff (Nat.cast_pos.2 Fintype.card_pos).ne' two_ne_zero, one_mul]
    exact_mod_cast long.trans (by simp : 2 ^ n = Fintype.card (Str n))
  linarith [(abs_le.1 (close_statDist (F.withOwnBits n) (F.withZeros n) explained)).2]

end FunctionalEncryption

/-- The second half of the proof of Corollary 1.2. -/
theorem FunctionalEncryptionExists.oneWayFunctionExists {L : Level} [L.IsStandard] (h : FunctionalEncryptionExists L) :
    OneWayFunctionExists L := by
  obtain ⟨a, _, c, F, setup, -, encrypt, -, correct, secure⟩ := h
  have ha := setup.length
  have hc : PTime enc c := (encrypt.call₂ (x := fun _ _ => 0) (x' := fun _ _ => 0) PTime.self (by ptime) (by ptime)).length
  refine .of_far (μ := fun τ => (F τ).withOwnBits (a τ + 1)) (ν := fun τ => (F τ).withZeros (a τ + 1)) ?_ ?_
    (.const 2) ?_ ?_
  · unfold FunctionalEncryption.withOwnBits FunctionalEncryption.encryptBits
    efficient [setup.call, encrypt.call₂]
  · unfold FunctionalEncryption.withZeros FunctionalEncryption.encryptBits
    efficient [setup.call, encrypt.call₂]
  · exact (eventually_gt_atTop 0).mono fun τ pos =>
      ⟨two_pos, by simpa using (correct τ).far (n := a τ + 1) pos (by simp [pow_succ])⟩
  · exact Level.of_reduces secure <| .linear (by monotonic) (by monotonic) (.const 1)
      (polyBounded_of_pbound ha.pbound).succ (.const 1) <| .of_forall fun τ S ε _ h =>
        (h.withOwnBits (by omega)).mono (by omega) (by simp)

end PathHiding
