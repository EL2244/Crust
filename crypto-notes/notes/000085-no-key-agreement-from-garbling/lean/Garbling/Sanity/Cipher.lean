import Garbling.Corollaries.Weaker

/-!
# The garbled cipher is among the protocols

The separations are about protocols that use garbling. Here is the one of Example 2.1, with its cost and its keys.
-/

noncomputable section
namespace Garbling.Sanity
open Cryptography Classical Separation Shared

variable {ℓ : Lengths}

/-- The first `n` bits of a string. -/
def bits (n : ℕ) (s : List Bool) : Word n := fun i => s.getD i false

/-- Alice's secret is a seed followed by a key. She garbles the circuit for that key, and sends it with all its labels.
Bob evaluates it on a random input, which is his key, and sends back the output for Alice to decrypt. -/
def garbledCipher (ℓ : Lengths) (ι : Shape) (code : List Bool → Word ι.size)
    (decrypt : List Bool → List Bool → QueryAlg Call (List Bool) (List Bool)) : StringProtocol Call where
  secretA := randomString (ι.κ + ι.κ)
  secretB := randomString ι.inputs
  messages := 2
  sayA a _ := (PlainCall.garble ι (bits _ a) (code (a.drop ι.κ))).serve
  sayB x tr := .query (.ev ι (ℓ.select ι (tr.getD 0 []) (bits _ x)))
  keyA a tr := decrypt (a.drop ι.κ) (tr.getD 1 [])
  keyB x _ := .ret x

/-- If the circuits and the decryption are of polynomial size, then so is the protocol. In every correct implementation
in which decryption inverts the circuits, the keys always agree. -/
theorem garbledCipher_is_a_protocol (L : Language ℓ) {ι : ℕ → Shape} {code : ∀ κ, List Bool → Word (ι κ).size}
    {decrypt : ℕ → List Bool → List Bool → QueryAlg Call (List Bool) (List Bool)} {a : ℕ}
    (short : ∀ κ, (ι κ).unary ≤ (κ + 2) ^ a)
    (cheap : ∀ κ key y, (decrypt κ key y).CostsAtMost (Call.wires ℓ) ((κ + 2) ^ a)) :
    (∃ d, ∀ κ, ProtocolCost (garbledCipher ℓ (ι κ) (code κ) (decrypt κ)) (Call.wires ℓ) ((κ + 2) ^ d)) ∧
    ∀ P, L.Implementation P → ∀ κ,
      (∀ key x, (decrypt κ key (List.ofFn ((L.circuit (ι κ) (code κ key) x).run P))).run P = List.ofFn x) →
        ((execution (garbledCipher ℓ (ι κ) (code κ) (decrypt κ)) P).pr fun (_, kA, kB) => kA = kB) = 1 := by
  refine ⟨?_, fun P correct κ inverts => Law.pr_eq_one_iff.2 fun o mem => ?_⟩
  · obtain ⟨c, label, garbled⟩ := ℓ.polynomial
    let n (κ : ℕ) : ℕ := (κ + 2) ^ a + ((κ + 2) ^ a) ^ c + 2 * (κ + 2) ^ a * ((κ + 2) ^ a + 2) ^ c
    obtain ⟨d, covers⟩ := (polyBounded_iff_le_pow (f := fun κ => 2 * ((n κ + 2) ^ 2 * n κ + n κ + n κ))).1 (by fun_prop)
    refine ⟨d, fun κ O s hs x hx => le_trans ?_ (covers κ)⟩
    have size := short κ
    have long := (garbled (ι κ)).trans (Nat.pow_le_pow_left size c)
    unfold Shape.unary at size
    have labels : (ι κ).inputs * ℓ.label (ι κ).κ ≤ (κ + 2) ^ a * ((κ + 2) ^ a + 2) ^ c :=
      Nat.mul_le_mul (by omega) ((label _).trans (Nat.pow_le_pow_left (by omega) c))
    have wires : (ι κ).κ + (ι κ).size + ℓ.garbled (ι κ) + 2 * (ι κ).inputs * ℓ.label (ι κ).κ ≤ n κ := by
      simp only [n, Nat.mul_assoc]; omega
    refine two_mul (_ : ℕ) ▸ Cheap.protocolCost (fun s _ O => Within.asked ?_ O) O s hs x hx
    refine QueryAlg.CostsAtMost.bind (QueryAlg.CostsAtMost.bind ?_ fun _ => ?_) fun _ => ?_
    · exact ((PlainCall.garble_cost (ℓ := ℓ) (ι κ) _ _ rfl).mono
        (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.add_le_add_right wires 2) 2) wires)).map _
    · exact (QueryAlg.costsAtMost_query.2 (by simp only [Call.wires, Lengths.pair, n, Nat.mul_assoc]; omega)).map _
    · exact ((cheap κ _ _).mono (by simp only [n]; omega)).map _
  · obtain ⟨s, -, mem⟩ := Law.mem_support_bind.1 mem
    obtain ⟨_, drawn, rfl⟩ := Law.mem_support_map.1 mem
    obtain ⟨x, -, rfl⟩ := Law.mem_support_map.1 drawn
    have same : bits _ (List.ofFn x) = x := funext fun i => by simp [bits]
    show (decrypt κ _ (P (.ev _ (ℓ.select _ ((PlainCall.garble _ _ _).serve.run P) (bits _ (List.ofFn x)))))).run P = _
    rw [same, (PlainCall.run_garble correct _ _ _).2, correct.correct, inverts]
    rfl

end Garbling.Sanity
