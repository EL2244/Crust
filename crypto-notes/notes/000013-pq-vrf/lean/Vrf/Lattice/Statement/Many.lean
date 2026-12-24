import Vrf.Lattice.Statement.Secrecy
/-! # Several keys (proofs.md, end of section 6)

A reduction plays all users but one. It makes n keys, at eight calls each, and answers a request with at most 8,193 calls. -/
noncomputable section
namespace Vrf.Lattice.Claims.Step6
open Classical Common Vrf.Core Quantum
variable (S : Step6) [NeZero S.P.q]

/-- n users, with no corruption. -/
abbrev crowd (P : Params) (rule : Rule) (n : ℕ) := (scheme P rule).lasting n false true
/-- The tester against user j alone. -/
abbrev single (P : Params) (rule : Rule) {n : ℕ} (j : Fin n) := Scheme.hybrid (crowd P rule n) j fun _ => unif Output
/-- The forger against user j alone. -/
abbrev forger (P : Params) (rule : Rule) {n : ℕ} (j : Fin n) :=
  Scheme.embeds (crowd P rule n) j fun g : Fin n × Input × Bytes => ((0 : Fin 1), g.2)
/-- A claim on attackers with N ≤ 2^64 requests to n users. h′ counts the calls of the reduction too. -/
def Crowds {Q α : Type} {R : Bytes ⊕ Q → Type} (n : ℕ) (claim : Attacker (Fin n → Bytes) _ R α → (q d h' N : ℕ) → Prop) : Prop :=
  ∀ A q d h N, A.Caps Sum.isLeft 1 q d h → Sends Sum.isLeft A.shadow N → N ≤ 2 ^ 64 → claim A q d (8 * n + 8193 * N + h) N
/-- **Pseudorandomness for n keys:** a sum of n bounds of Theorem 4. -/
def ManyPseudorandom (root last : ℕ) : Prop := ∀ rule, Precise S.P rule → ∀ n,
  let U := user S.P rule; let μ := fun _ => unif Output; let all := (scheme S.P rule).system (crowd S.P rule n)
  Crowds (R := all.Tests) n fun A q d h N => |all.pseudorandom (rom S.P) (fun _ => unif Output) A.shadow| ≤
    ∑ j, (let B := (single S.P rule j).run A.shadow; S.lattices ((U.answers μ true).run B) + S.lattices ((U.answers μ false).run B)) +
      n * (2 * rest root last q d (h + 2 * N + 8) N)
/-- **Theorem 5 for n keys.** -/
def ManyUnaltered (root last : ℕ) : Prop := ∀ rule, Precise S.P rule → ∀ n, let all := (scheme S.P rule).system (crowd S.P rule n)
  Crowds (R := Two _ all.Reply) n fun A q d h N => all.chance (rom S.P) (Scheme.mauls _) A.shadow ≤
    ∑ j, S.lattices ((tester S.P).run ((forger S.P rule j).run A.shadow)) +
      n * (work q d (h + 2 * N + 18) / 2 ^ S.P.T + rest root last q d (h + 2 * N + 18) N)
/-- The circuit of the code c, cut at h classical calls, keeps the counts, so `Lifts` and `TestLifts` apply to it. -/
def Carries {I J Q G α β : Type} {R : Bytes ⊕ Q → Type} {RG : Bytes ⊕ G → Type} (c : Code I R α J RG β) (b : β) (A : Attacker I _ R α)
    (q d h N : ℕ) : Prop := let B := (A.inside c).trimmed Sum.isLeft b h
  B.Caps Sum.isLeft 1 q d h ∧ Sends Sum.isLeft B.shadow N ∧ ∀ z, Same (c.run A.shadow z) (B.shadow z)
def ManyLifts (P : Params) : Prop := ∀ rule n (j : Fin n), Crowds n (Carries (single P rule j) False) ∧
  Crowds n (Carries (forger P rule j) (0, ⟨[], by simp⟩, []))
end Vrf.Lattice.Claims.Step6
