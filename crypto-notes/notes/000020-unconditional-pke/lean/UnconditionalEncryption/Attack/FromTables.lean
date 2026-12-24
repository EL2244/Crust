import UnconditionalEncryption.Parameters
import UnconditionalEncryption.Size.StandardProtocol

/-!
# Decrypting from the tables

This is the second half of Proposition 15.1. Once Eve knows the tables, she tries every puzzle that Bob may have chosen.
Her only difficulty is therefore to make the look-ups.
-/

noncomputable section
namespace UnconditionalEncryption
open Complexity Matrix
set_option synthInstance.maxSize 2048

namespace Protocol
variable (P : Protocol)

/-- Eve's key bit: she looks for a puzzle that leads to Bob's message and to the key 1. -/
def eveKey (b : P.Table) (y : P.AliceMessage) (z : P.BobMessage) : F2 :=
  flag (∃ γ, P.bobMessage b y γ = z ∧ P.bobKey b y γ = 1)

/-- Alice can tell the key from Bob's message, so all puzzles that lead to this message give the same key. -/
theorem eveKey_eq (b : P.Table) (α : P.AliceCoins) (γ : P.BobCoins) :
    P.eveKey b (P.aliceMessage b α) (P.bobMessage b (P.aliceMessage b α) γ) = P.bobKey b (P.aliceMessage b α) γ := by
  have found : (∃ γ', P.bobMessage b (P.aliceMessage b α) γ' = P.bobMessage b (P.aliceMessage b α) γ ∧
      P.bobKey b (P.aliceMessage b α) γ' = 1) ↔ P.bobKey b (P.aliceMessage b α) γ = 1 :=
    ⟨fun ⟨γ', same, one⟩ => by rw [← P.keys_agree, ← same, P.keys_agree, one], fun one => ⟨γ, rfl, one⟩⟩
  have flag_eq : ∀ κ : F2, flag (κ = 1) = κ := by decide
  simp only [eveKey, found, flag_eq]

end Protocol

namespace Design
variable {ℓ : ℕ} (D : Design ℓ)

/-- All the tables written out, each with Alice's message. -/
abbrev Expanded : Type := Fin D.k → D.protocol.Table × D.protocol.AliceMessage

/-- What Eve computes once for each public key, by making all the look-ups. -/
def expand (pk : D.PublicKey) : D.Expanded := fun i => (D.table pk.1 pk.2.1 i, pk.2.2 i)

/-- What she does for each ciphertext: she finds the key bits and removes the pad. -/
def decryptFromTables (t : D.Expanded) (c : D.Ciphertext) : Str ℓ :=
  D.G *ᵥ (fun i => D.protocol.eveKey (t i).1 (t i).2 (c.1 i)) + c.2

theorem decryptFromTables_encrypt (x : D.GenCoins) (m : Str ℓ) (γ : D.EncCoins) :
    D.decryptFromTables (D.expand (D.publicKey x)) (D.encrypt (D.publicKey x) m γ) = m := by
  simp only [decryptFromTables, expand, encrypt, publicKey, Protocol.eveKey_eq]
  exact LinearBits.add_add_cancel_left _ _

end Design

/-- The OR of several tests. -/
theorem hasCirc_flag_exists {X ι : Type} [Bits X] [Fintype ι] {p : ι → X → Prop} [∀ i x, Decidable (p i x)]
    [∀ x, Decidable (∃ i, p i x)] {s : ℕ} (tests : ∀ i, HasCirc (fun x => flag (p i x)) s) :
    HasCirc (fun x => flag (∃ i, p i x)) (Fintype.card ι * (s + 1) + 1) := by
  have noneHolds := HasCirc.prod_unary Finset.univ (fun _ holds => holds + 1) fun i _ => tests i
  refine (noneHolds.op (· + ·) ((IsProj.const 1).hasCirc (s := 0))).congr fun x => ?_
  have product : ∏ i, (flag (p i x) + 1) = if ¬∃ i, p i x then 1 else 0 :=
    (F2.prod_eq_ite Finset.univ (fun i => flag (p i x) + 1) (by simp [flag])).symm
  change _ = ∏ i, (flag (p i x) + 1) + 1
  rw [product, flag, ite_not]
  split <;> rfl

/-- Eve runs Bob's step, of `O(N⁴)` gates, for each of his at most `N` puzzles. -/
theorem Protocol.hasCirc_eveKey : ∃ C, ∀ (P : Protocol) (h : ℕ), P.IsStandard h →
    HasCirc (fun x : P.Table × P.AliceMessage × P.BobMessage => P.eveKey x.1 x.2.1 x.2.2) (C * P.N ^ 5) := by
  obtain ⟨C, bob⟩ := Protocol.exists_hasCirc_bob
  refine ⟨C + 4, fun P h std => ?_⟩
  have tryPuzzle (γ : P.BobCoins) : HasCirc (fun x : P.Table × P.AliceMessage × P.BobMessage =>
      flag (P.bobMessage x.1 x.2.1 γ = x.2.2 ∧ P.bobKey x.1 x.2.1 γ = 1)) (C * P.N ^ 4 + 2 * (P.L + 2)) := by
    have reply := (bob P h std).comp_proj (f := fun x : P.Table × P.AliceMessage × P.BobMessage => (x.1, x.2.1, γ)) (by fun_prop)
    have compared := reply.eqTest ((IsProj.id.snd.snd.prodMk (IsProj.const 1)).hasCirc (s := 0))
    refine (compared.congr fun x => by simp only [flag, Prod.mk.injEq]).mono ?_
    simp only [len_prod, len_fun, len_F2, Fintype.card_fin]
    omega
  refine (hasCirc_flag_exists tryPuzzle).mono ?_
  have puzzles : Fintype.card P.BobCoins ≤ P.N := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, std.N_eq, std.outer_m]
    exact Nat.pow_le_pow_right two_pos (by omega)
  have short : P.L + 2 ≤ P.N := by
    rw [std.N_eq, std.L_eq]
    exact le_trans (by omega) Nat.lt_two_pow_self.le
  generalize P.N = N at puzzles short
  have le_pow := Nat.le_self_pow four_ne_zero N
  calc _ ≤ N * (C * N ^ 4 + 3 * N ^ 4) + N ^ 5 := Nat.add_le_add (Nat.mul_le_mul puzzles (by omega)) (Nat.pow_pos (by omega))
    _ = (C + 4) * N ^ 5 := by ring

/-- Trying all puzzles takes `O(N⁵)` gates in each execution. -/
theorem hasCirc_decryptFromTables : ∃ C : ℕ, ∀ {ℓ c₀ n p : ℕ} (D : Design ℓ), D.IsStandard c₀ n p →
    HasCirc (fun x : D.Expanded × D.Ciphertext => D.decryptFromTables x.1 x.2)
      (C * (D.k * D.protocol.N ^ 5) + (c₀ + 1) * ℓ) := by
  obtain ⟨C, eve⟩ := Protocol.hasCirc_eveKey
  refine ⟨C, fun D std => ?_⟩
  have keyBits : HasCirc (fun (x : D.Expanded × D.Ciphertext) i => D.protocol.eveKey (x.1 i).1 (x.1 i).2 (x.2.1 i)) _ :=
    .pi_const fun i => (eve _ _ std.protocol).comp_proj
      (f := fun x : D.Expanded × D.Ciphertext => ((x.1 i).1, (x.1 i).2, x.2.1 i)) (by fun_prop)
  refine ((std.padCircuit.comp keyBits).add (IsProj.id.snd.snd.hasCirc (s := 0))).mono (le_of_eq ?_)
  simp only [len_fun, len_F2, Fintype.card_fin]
  ring

end UnconditionalEncryption
