import MerkleKeySize.Definitions
import Shared.Cryptography.Ideal.Basic
import Shared.Probability.Basic

/-!
# Writing the messages as bit strings

The two constructions send messages of their natural types. A type with at most `2ᵇ` elements can be written in `b` bits,
and this changes nothing else about a scheme.
-/

noncomputable section
namespace MerkleKeySize
open Cryptography

theorem card_bitString (n : ℕ) : Fintype.card (BitString n) = 2 ^ n := by simp

theorem log_card_bitString (n : ℕ) : Real.log (Fintype.card (BitString n)) = n * Real.log 2 := by
  rw [card_bitString, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]

namespace KEM
variable {PK CT PK' CT' Key : Type}

/-- In the honest execution, the coins may be drawn before the oracle. -/
theorem pr_session (E : KEM PK CT Key) (event : E.Session → Prop) :
    E.session.pr event = (unif E.AliceCoins).ex fun r => (unif E.BobCoins).ex fun ω => (unif E.Oracle).pr fun O =>
      event ⟨O, ((E.gen r).run O).1, ((E.enc ((E.gen r).run O).1 ω).run O).1, ((E.enc ((E.gen r).run O).1 ω).run O).2,
        (E.dec ((E.gen r).run O).2 ((E.enc ((E.gen r).run O).1 ω).run O).1).run O⟩ :=
  (Law.ex_comm ..).trans (Law.ex_congr _ fun _ => Law.ex_comm ..)

variable [Nonempty PK] [Nonempty CT] [Fintype Key] [Nonempty Key]

/-- The same scheme, with its messages written by `f` and `g`. -/
abbrev encode (E : KEM PK CT Key) (f : PK → PK') (g : CT → CT') : KEM PK' CT' Key where
  Point := E.Point
  Value := E.Value
  AliceCoins := E.AliceCoins
  BobCoins := E.BobCoins
  SecretKey := E.SecretKey
  gen r := (E.gen r).map fun keys => (f keys.1, keys.2)
  enc pk ω := (E.enc (f.invFun pk) ω).map fun bob => (g bob.1, bob.2)
  dec sk ct := E.dec sk (g.invFun ct)

/-- `E'` has every guarantee that `E` has. -/
structure AsGoodAs (E' : KEM PK' CT' Key) (E : KEM PK CT Key) : Prop where
  queries : ∀ {W}, E.QueriesAtMost W → E'.QueriesAtMost W
  nonAdaptive : ∀ {W}, E.NonAdaptiveAlice W → E'.NonAdaptiveAlice W
  failure : E'.failure = E.failure
  security : ∀ {bits}, E.HasSecurity bits → E'.HasSecurity bits
  withstands : ∀ {q ε}, E.Withstands q ε → E'.Withstands q ε

theorem encode_asGoodAs (E : KEM PK CT Key) {f : PK → PK'} {g : CT → CT'} (hf : f.Injective) (hg : g.Injective) :
    (E.encode f g).AsGoodAs E := by
  have session : (E.encode f g).session = E.session.map fun s => ⟨s.oracle, f s.pk, g s.ct, s.sharedKey, s.decapsulation⟩ := by
    simp [session, Function.leftInverse_invFun hf _, Function.leftInverse_invFun hg _]
  have alice O r ct : (E.encode f g).aliceQueries O r ct = E.aliceQueries O r (g.invFun ct) := by simp [aliceQueries]
  exact {
    queries := fun h => ⟨fun O r ct => alice O r ct ▸ h.alice .., fun O pk ω => by simpa using h.bob ..⟩
    nonAdaptive := fun h r => (h r).imp fun S hS => ⟨hS.1, fun O ct => alice O r ct ▸ hS.2 O _⟩
    failure := by simp only [failure, agreement, session, Law.pr_map]
    security := fun h T Eve pos bounded => by
      simpa only [success, session, Law.pr_map] using h T (fun pk ct => Eve (f pk) (g ct)) pos fun _ _ => bounded ..
    withstands := fun h T D few bounded => by
      simpa only [advantage, session, Law.pr_map] using h T (fun pk ct => D (f pk) (g ct)) few fun _ _ _ => bounded .. }

theorem exists_on_bitStrings [Fintype PK] [Fintype CT] (E : KEM PK CT Key) {b l : ℕ} (hb : Fintype.card PK ≤ 2 ^ b)
    (hl : Fintype.card CT ≤ 2 ^ l) : ∃ E' : KEM (BitString b) (BitString l) Key, E'.AsGoodAs E :=
  have ⟨f⟩ := Function.Embedding.nonempty_of_card_le (hb.trans (card_bitString b).ge)
  have ⟨g⟩ := Function.Embedding.nonempty_of_card_le (hl.trans (card_bitString l).ge)
  ⟨_, E.encode_asGoodAs f.injective g.injective⟩

end KEM
end MerkleKeySize
