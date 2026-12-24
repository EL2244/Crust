import WhiteBox.Protocols.Execution

/-!
# The program is the ciphertext (Section 2.3)

With a compiler, Bob's answers are just random strings, so Alice can invent them and send the whole conversation at once.
Bob then plants her entries in a random key. The key is still uniform, and the result is distributed exactly as a real
execution.
-/

noncomputable section
namespace WhiteBox
open Complexity Cryptography

namespace Generator
variable {p : Params} (G : Generator p)

/-- Alice's coins: those for the round permutations and for the target, her input, and the entries that she invents. -/
abbrev SecretKey : Type := Str G.r₀ × TargetCoins p × Block p × Entries p

/-- Her message has the addresses in place of the input. -/
abbrev PublicKey : Type := Str G.r₀ × TargetCoins p × Addresses p × Entries p

/-- She finds the round permutations by running the compiler on the zero key. -/
def invent : G.SecretKey → G.PublicKey := fun (ρ₀, r, v, s) =>
  (ρ₀, r, first ((targetOf r).table + 1) (accessPattern (G.round (G.pub (ρ₀, 0, 0))) (constTables s) v),
    first (targetOf r).table s)

/-- The key `k`, with her entries at her addresses. -/
def plant (k : Key p) : G.PublicKey → Key p := fun (_, r, c, s) =>
  (fun ℓ x => if ℓ.val < (targetOf r).table ∧ x = c ℓ then s ℓ else k.1 ℓ x, k.2)

/-- Bob's view, from her message and his own coins. -/
def reply (pk : G.PublicKey) (ω : Key p × Str G.r₁) : G.Execution := (((pk.1, G.plant ω.1 pk, ω.2), pk.2.1), pk.2.2.1)

/-- The coins of the real execution that the two messages amount to. -/
def fold (sk : G.SecretKey) (ω : Key p × Str G.r₁) : G.BobCoins × Block p := ((G.reply (G.invent sk) ω).1, sk.2.2.1)

/-- Alice's message can be read off a transcript, since `W` begins with `ρ₀`. -/
def publicKeyOf : G.Transcript → G.PublicKey := fun (W, r, c, s, _) => (fun i => orZero W i.val, r, c, s)

namespace IsCompiler
variable {G} (compiler : G.IsCompiler) (sk : G.SecretKey) (ω : Key p × Str G.r₁)
include compiler

/-- As far as the target, Alice's input has the announced addresses under the planted key. -/
theorem addresses_fold {ℓ : Fin p.L} (before : ℓ.val ≤ (targetOf sk.2.1).table) :
    (G.execute (G.fold sk ω)).2 ℓ = (G.invent sk).2.2.1 ℓ := by
  simp only [execute, fold, reply, invent, compiler.key, first_of_lt (Nat.lt_succ_of_le before)]
  rw [compiler.round]
  refine accessPattern_congr fun i earlier => ?_
  have planted : i.val < (targetOf sk.2.1).table := lt_of_lt_of_le earlier before
  exact (ite_eq_left ⟨planted, (first_of_lt (Nat.lt_succ_of_lt planted)).symm⟩).trans (first_of_lt planted)

theorem transcript_fold : G.transcript (G.execute (G.fold sk ω)) = G.transcript (G.reply (G.invent sk) ω) :=
  G.transcript_congr fun _ => compiler.addresses_fold sk ω

theorem bobOutput_fold : G.bobOutput (G.execute (G.fold sk ω)) = G.bobOutput (G.reply (G.invent sk) ω) :=
  G.bobOutput_congr fun _ => compiler.addresses_fold sk ω

theorem publicKeyOf_reply : G.publicKeyOf (G.transcript (G.reply (G.invent sk) ω)) = G.invent sk := by
  simp only [publicKeyOf, transcript, conversation, reply, invent, compiler.key, first_first, min_self,
    Prod.mk.injEq, true_and]
  refine ⟨funext fun i => ?_, first_eq_iff.2 fun ℓ h => (ite_eq_left ⟨h, rfl⟩).trans (first_of_lt h)⟩
  generalize G.plant _ _ = k
  have included := compiler.included sk.1 k ω.2
  have inside : i.val < G.length := i.2.trans_le (by simpa using included.length_le)
  simpa [orZero, inside] using (included.getElem (i := i.val) (by simp)).symm

/-- **Planting leaves the key uniform.** It swaps the invented entries with those that they displace, and this can be
undone. -/
theorem law_fold : (law fun z : G.SecretKey × Key p × Str G.r₁ => G.fold z.1 z.2) = unif _ := by
  let displaced (sk : G.SecretKey) (k : Key p) : Entries p :=
    fun ℓ => if ℓ.val < (targetOf sk.2.1).table then k.1 ℓ ((G.invent sk).2.2.1 ℓ) else sk.2.2.2 ℓ
  let unfold (y : (G.BobCoins × Block p) × Entries p) : G.SecretKey × Key p × Str G.r₁ :=
    let pk := G.publicKeyOf (G.transcript (G.execute y.1))
    ((pk.1, pk.2.1, y.1.2, fun ℓ => if ℓ.val < (targetOf pk.2.1).table then pk.2.2.2 ℓ else y.2 ℓ),
      G.plant y.1.1.1.2.1 (pk.1, pk.2.1, pk.2.2.1, y.2), y.1.1.1.2.2)
  refine law_fst_of_bijective (e := fun z : G.SecretKey × Key p × Str G.r₁ => (G.fold z.1 z.2, displaced z.1 z.2.1))
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨Function.LeftInverse.injective (g := unfold) fun ⟨sk, ω⟩ => ?_,
      by simp only [Fintype.card_prod]; ring⟩)
  simp only [unfold, compiler.transcript_fold, compiler.publicKeyOf_reply]
  obtain ⟨ρ₀, r, v, s⟩ := sk
  obtain ⟨⟨T, K⟩, ρ₁⟩ := ω
  simp only [displaced, fold, reply, plant, invent, Prod.mk.injEq, true_and, and_true]
  refine ⟨funext fun ℓ => ?_, funext₂ fun ℓ x => ?_⟩
  · by_cases planted : ℓ.val < (targetOf r).table <;> simp only [planted, ite_true, ite_false, first_of_lt]
  · by_cases planted : ℓ.val < (targetOf r).table <;> simp +contextual [planted]

end IsCompiler
end Generator

namespace PGenerator
variable {α : Type} {e : α → Tree} {p : α → Params} {G : ∀ a, Generator (p a)} {π : Power} (h : PGenerator e G π)
  {pk : ∀ a, (G a).PublicKey}
include h

@[ptime] theorem invent {sk : ∀ a, (G a).SecretKey} (hsk : PTime e sk) : Time e (fun a => (G a).invent (sk a)) π := by
  simp only [Generator.invent]; relative

@[ptime] theorem plant {k : ∀ a, Key (p a)} (hk : PTime e k) (hpk : PTime e pk) :
    PTime e fun a => (G a).plant (k a) (pk a) := by simp only [Generator.plant]; ptime

@[ptime] theorem reply {ω : ∀ a, Key (p a) × Str (G a).r₁} (hpk : PTime e pk) (hω : PTime e ω) :
    PTime e fun a => (G a).reply (pk a) (ω a) := by unfold Generator.reply; ptime

@[ptime] theorem publicKeyOf {τ : ∀ a, (G a).Transcript} (hτ : PTime e τ) : PTime e fun a => (G a).publicKeyOf (τ a) := by
  simp only [Generator.publicKeyOf]; ptime

end PGenerator
end WhiteBox
