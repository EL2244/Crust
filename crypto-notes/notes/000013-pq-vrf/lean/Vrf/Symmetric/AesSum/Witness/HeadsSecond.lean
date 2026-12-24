import Vrf.Symmetric.AesSum.Many
import Vrf.Symmetric.AesSum.Keyed
/-! # The quantum bound, read at numbers, and the counts of its distinguishers -/
noncomputable section
namespace Vrf.Symmetric.AesSum.Witness
open Classical Common Quantum Vrf.Core Setting

/-- For m + 1 users and n requests with n + m ≤ 2^64, the terms beside the cipher are 3 W/2^128 + 2^-54 up to the work 2^124. The terms
with free parameters are the written ones. -/
theorem many_read (C : Setting) (m : ℕ) (A : (C.crowd (m + 1)).Player Prop) (q d h n : ℕ) (u : C.MeetsAll _ A q d h n) :
    let W := work q d (h + n + 1); let δ := (C.sims _).delta C.world (fun _ => unif C.X) A; let a := |C.prps _ ((C.tellers _).run A ())|
    (Fintype.card C.X = 2 ^ 128 → n + m ≤ 2 ^ 64 → W ≤ 2 ^ 124 → δ ≤ a + 3 * W / 2 ^ 128 + 1 / 2 ^ 54) ∧
    ∀ t, 1 ≤ t → 2 * t * (2 * (n + m) + 2) < Fintype.card C.X → 2 * W * (C.N + 2) < C.N ^ 2 → let x := 2 * W * (C.N + 2) / C.N ^ 2
      let e : ℝ := (n + m : ℕ)
      δ ≤ a + x / (2 * (1 - x)) + C.N * (8 * W / C.N) ^ t + (t * (e + 1) / C.N + t * (e + 1) * ((2 * e + 2) / C.N) ^ 2 / (1 - 2 * t * (2 * e + 2) / C.N)) :=
  ⟨fun c s w => manyUsers.2.1 C m A q d h n u c s (w.trans (by norm_num)), fun t a b c => manyUsers.1 C m A q d h n t u a b c⟩
/-- The distinguishers for one user, for tests of keys and for m users keep the queries and layers, and call their permutations 2 n + 2,
2 n + 2 and 2 n + 2 m times. -/
theorem lifts_read (C : Setting) (q d c n j : ℕ) (b : ∀ s, Law.Calls (fun _ => true) (C.base s) j) :
    (∀ A : Attacker C.PK (C.Call ⊕ C.values.Ask) (Two C.Ans C.values.Reply) Prop, A.Caps Sum.isLeft 1 q d c →
      (∀ pk, Law.Calls C.requests (A.shadow pk) n) → C.Meets A.shadow q d c n ∧ C.sim.Still (fun _ => unif C.X) 1 ∧
      Lifts (fun p => C.teller.run p) A Sum.isLeft (Law.Plain Sum.isLeft · 1) q d (j + n + c) ∧
      Law.Calls Sum.isRight (C.teller.run A.shadow ()) (2 * n + 2)) ∧
    (∀ (A : Attacker C.PK (C.Call ⊕ C.keyed.tested.Ask) (Two C.Ans C.keyed.tested.Reply) Prop), A.Caps C.keyed.tested.mark 1 q d c →
      (∀ pk, Law.Calls C.requests (A.shadow pk) n) → (∀ k x, Law.Calls (fun _ => true) (C.enc k x) 1) →
      C.Probes A.shadow q d c n ∧ (C.keyed.blank (unif C.PK)).Still (fun _ => unif C.X) 1 ∧
      Lifts (fun p => C.prober.run p) A Sum.isLeft (Law.Plain Sum.isLeft · 2) q d (j + n + 2 * c) ∧
      Law.Calls Sum.isRight (C.prober.run A.shadow ()) (2 * n + 2)) ∧
    ∀ m (A : Attacker (Fin m → C.PK) (C.Call ⊕ (C.crowd m).Ask) (Two C.Ans (C.crowd m).Reply) Prop), A.Caps Sum.isLeft 1 q d c →
      (∀ pk, Law.Calls C.requests (A.shadow pk) n) → C.MeetsAll m A.shadow q d c n ∧ (C.sims m).Still (fun _ => unif C.X) 1 ∧
      Lifts (fun p => (C.tellers m).run p) A Sum.isLeft (Law.Plain Sum.isLeft · 1) q d (m * j + n + c) ∧
      Law.Calls Sum.isRight ((C.tellers m).run A.shadow ()) (2 * n + 2 * m) :=
  ⟨fun A a r => quantum.2.2 C A q d c n j a r b, fun A a r e => telling.2.2 C A q d c n j 1 a r b e,
    fun m A a r => manyUsers.2.2 C m A q d c n j a r b⟩
/-- The distinguisher for m users answers a request with two calls of that user's permutation, at the hash of that user's key, and
returns the attacker's word. -/
theorem tellers_pin (C : Setting) (m : ℕ) (s : Fin m → C.PK) (u : Fin m) (x : C.In) (a : Prop) :
    (C.tellers m).host (.inr (.output (u, x))) s = (fun v => (some v, s)) <$> (do
      let e ← C.ups m (.inr (s u, x)); pure ((← C.boxes m u e.1) + (← C.boxes m u e.2))) ∧
    (∀ y, (C.tellers m).host (.inl y) s = (·, s) <$> C.ups m y) ∧ (C.tellers m).last a s = pure a := ⟨rfl, fun _ => rfl, rfl⟩
end Vrf.Symmetric.AesSum.Witness
