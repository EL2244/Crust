import OneWayHelp.Protocol.ThreeMessages
import OneWayHelp.Machines.Exchanges

/-! # Writing a protocol out in bits

The parties of an `Exchange` have strings for coins, messages and keys. They draw their secrets from the coins, and send
the codes of their messages. -/

noncomputable section
namespace OneWayHelp
open Complexity Cryptography

/-- A common length for coins, messages and keys, and a way to draw the secrets. -/
structure Format (A B M₁ M₂ M₃ K : Type) [Finite A] [Nonempty A] [Finite B] [Nonempty B] [Coded M₁] [Coded M₂]
    [Coded M₃] [Coded K] where
  size : ℕ
  secretA : List Bool → A
  secretB : List Bool → B
  uniformA : (law fun c : Fin size → Bool => secretA (List.ofFn c)) = unif A
  uniformB : (law fun c : Fin size → Bool => secretB (List.ofFn c)) = unif B
  fits : ∀ m : (M₁ × M₂ × M₃) × K, codeLength m ≤ size

namespace ThreeMessages
section
variable {A B M₁ M₂ M₃ K : Type} [Finite A] [Nonempty A] [Finite B] [Nonempty B] [Coded M₁] [Coded M₂] [Coded M₃]
  [Coded K] (P : ThreeMessages A B M₁ M₂ M₃ K) (F : Format A B M₁ M₂ M₃ K)

/-- The protocol on strings. -/
def toExchange : Exchange where
  size := F.size
  messages := 3
  alice.say q := (ofPrefix M₁ (q.2.getD 0 [])).elim [] fun m₁ => encode (P.second (F.secretA q.1, m₁))
  alice.key q := (ofPrefix M₁ (q.2.getD 0 [])).elim [] fun m₁ => (ofPrefix M₃ (q.2.getD 2 [])).elim [] fun m₃ =>
    encode (P.finish (F.secretA q.1, m₁, m₃))
  bob.say q := if q.2.length = 0 then encode (P.first (F.secretB q.1))
    else (ofPrefix M₂ (q.2.getD 1 [])).elim [] fun m₂ => encode (P.third (F.secretB q.1, m₂)).1
  bob.key q := (ofPrefix M₂ (q.2.getD 1 [])).elim [] fun m₂ => encode (P.third (F.secretB q.1, m₂)).2

/-- The transcript as strings. -/
def write (t : M₁ × M₂ × M₃) : Transcript := [encode t.1, encode t.2.1, encode t.2.2]

/-- Nothing is lost by cutting to the common length. -/
theorem take_encode (m : (M₁ × M₂ × M₃) × K) :
    (encode m.1.1).take F.size = encode m.1.1 ∧ (encode m.1.2.1).take F.size = encode m.1.2.1 ∧
      (encode m.1.2.2).take F.size = encode m.1.2.2 ∧ (encode m.2).take F.size = encode m.2 := by
  have fits : (enc m.1.1).size + ((enc m.1.2.1).size + (enc m.1.2.2).size + 1) + 1 + (enc m.2).size + 1 ≤ F.size :=
    (codeLength_eq m).ge.trans (F.fits m)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact List.take_of_length_le ((codeLength_eq _).trans_le (by omega))

theorem execution_toExchange :
    (P.toExchange F).execution = law fun s => ⟨write (P.run s).1, encode (P.keyA s), encode (P.run s).2⟩ := by
  have secrets : (law fun c : (Fin F.size → Bool) × (Fin F.size → Bool) =>
      (F.secretA (List.ofFn c.1), F.secretB (List.ofFn c.2))) = unif (A × B) :=
    (law_pair (fun c : Fin F.size → Bool => F.secretA (List.ofFn c))
      fun c : Fin F.size → Bool => F.secretB (List.ofFn c)).trans (by rw [F.uniformA, F.uniformB, unif_prod_unif])
  have history (a b : List Bool) : (P.toExchange F).history a b 3 = write (P.run (F.secretA a, F.secretB b)).1 := by
    obtain ⟨h₁, h₂, h₃, -⟩ := take_encode F (P.run (F.secretA a, F.secretB b))
    simp only [run] at h₁ h₂ h₃
    simp [Exchange.history, toExchange, write, run, h₁, h₂, h₃]
  rw [← law_comp secrets]
  refine law_congr (Ω := (Fin F.size → Bool) × (Fin F.size → Bool)) fun c => ?_
  simp only [show (P.toExchange F).messages = 3 from rfl, history]
  simp [toExchange, write, run, keyA]

theorem agreement_toExchange : (P.toExchange F).agreement = 1 - P.error := by
  rw [Exchange.agreement, execution_toExchange, pr_law, error, ← Law.pr_not]
  exact Law.pr_congr _ fun s => encode_injective.eq_iff.trans not_not.symm

/-- An eavesdropper on strings is an eavesdropper on the natural types. -/
theorem guessed_toExchange_le (E : Eavesdropper) (k₀ : K) :
    (P.toExchange F).guessed E ≤ P.guessed fun t => (ofPrefix K (E (write t))).getD k₀ := by
  rw [Exchange.guessed, execution_toExchange, pr_law]
  exact Law.pr_mono _ fun s (h : E (write (P.run s).1) = encode (P.run s).2) => by simp [h]

/-- An eavesdropper loses nothing if its guess is cut to the common length. -/
theorem guessed_le_take (E : Eavesdropper) :
    (P.toExchange F).guessed E ≤ (P.toExchange F).guessed fun t => (E t).take F.size := by
  simp only [Exchange.guessed, execution_toExchange, pr_law]
  exact Law.pr_mono _ fun s h => by rw [h, (take_encode F (P.run s)).2.2.2]

end
end ThreeMessages

variable {α Q R : Type} [Coded Q] [Coded R] {e : α → Tree} {O : α → Q → R} {A B M₁ M₂ M₃ K : α → Type}
  [∀ a, Coded (A a)] [∀ a, Coded (B a)] [∀ a, Coded (M₁ a)] [∀ a, Coded (M₂ a)] [∀ a, Coded (M₃ a)] [∀ a, Coded (K a)]

/-- A samplable law can be drawn from any string of coins that is long enough. -/
theorem exists_reader {μ : ∀ a, Law (A a)} (h : PSample e μ) : ∃ (r : α → ℕ) (read : ∀ a, List Bool → A a), PTime e r ∧
    (PTime (ext e fun _ => List Bool) fun p => read p.1 p.2) ∧
    ∀ a m, r a ≤ m → (law fun c : Fin m → Bool => read a (List.ofFn c)) = μ a := by
  obtain ⟨r, g, hr, hg, eq⟩ := h
  refine ⟨r, fun a l => g a fun i => if l.getD i.val false = true then 1 else 0, hr, by polytime, fun a m le => ?_⟩
  rw [eq, ← law_comp (law_decide m), ← law_comp (law_coordinates (Ω := F2) (Fin.castLE_injective le)) (g a)]
  refine law_congr fun ρ => congrArg (g a) (funext fun i => ?_)
  have entry : (List.ofFn fun j => decide (ρ j = 1)).getD i.val false = decide (ρ (Fin.castLE le i) = 1) := by
    simp [i.2.trans_le le, Fin.castLE]
  rw [entry]
  exact (by decide : ∀ x : F2, (if decide (x = 1) = true then 1 else 0) = x) _

variable [∀ a, Finite (A a)] [∀ a, Nonempty (A a)] [∀ a, Finite (B a)] [∀ a, Nonempty (B a)]

/-- The format can be used in polynomial time. -/
structure Format.Efficient (e : α → Tree) (F : ∀ a, Format (A a) (B a) (M₁ a) (M₂ a) (M₃ a) (K a)) : Prop where
  size : PTime e fun a => (F a).size
  secretA : PTime (ext e fun _ => List Bool) fun p => (F p.1).secretA p.2
  secretB : PTime (ext e fun _ => List Bool) fun p => (F p.1).secretB p.2

theorem Format.Efficient.pull {α' : Type} {e' : α' → Tree} {F : ∀ a, Format (A a) (B a) (M₁ a) (M₂ a) (M₃ a) (K a)}
    (h : Format.Efficient e F) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : Format.Efficient e' fun a => F (φ a) :=
  ⟨h.size.pull φ hφ, h.secretA.pull (fun p : Σ _ : α', List Bool => ⟨φ p.1, p.2⟩) (hφ.ext_map fun _ => List Bool),
    h.secretB.pull (fun p : Σ _ : α', List Bool => ⟨φ p.1, p.2⟩) (hφ.ext_map fun _ => List Bool)⟩

theorem exists_format (hA : PSample e fun a => unif (A a)) (hB : PSample e fun a => unif (B a))
    (short : Bounded e fun a => (M₁ a × M₂ a × M₃ a) × K a) :
    ∃ F : ∀ a, Format (A a) (B a) (M₁ a) (M₂ a) (M₃ a) (K a), Format.Efficient e F := by
  obtain ⟨rA, readA, hrA, hA, lawA⟩ := exists_reader hA
  obtain ⟨rB, readB, hrB, hB, lawB⟩ := exists_reader hB
  obtain ⟨b, hb, le⟩ := short
  obtain ⟨N, hN, le'⟩ := hb.exists_ptime
  exact ⟨fun a => ⟨rA a + rB a + N a, readA a, readB a, lawA a _ (by omega), lawB a _ (by omega), fun m =>
    (codeLength_eq m).trans_le (((le a m).trans (le' a)).trans (Nat.le_add_left ..))⟩,
    (hrA.addNat hrB).addNat hN, hA, hB⟩

theorem ThreeMessages.Efficient.offers {P : ∀ a, ThreeMessages (A a) (B a) (M₁ a) (M₂ a) (M₃ a) (K a)}
    {F : ∀ a, Format (A a) (B a) (M₁ a) (M₂ a) (M₃ a) (K a)} (hP : ThreeMessages.Efficient e P O)
    (hF : Format.Efficient e F) (h₁ : Recognized e M₁) (h₂ : Recognized e M₂) (h₃ : Recognized e M₃) :
    Offers e (fun a => (P a).toExchange (F a)) O := by
  obtain ⟨_, _, _, _⟩ := hP
  obtain ⟨size, _, _⟩ := hF
  refine .exchange (size.pair (.const 3)) ?_ ?_ ?_ ?_ <;> unfold ThreeMessages.toExchange <;> oracletime

end OneWayHelp
