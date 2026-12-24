import Vrf.Symmetric.Many.Main
import Vrf.Symmetric.Sharp.Witness.Met
/-! # The premises hold together for two users, at nine trees and with inputs of 256 bits -/
noncomputable section
namespace Vrf.Symmetric.Many.Witness
open Classical Vrf.Core Vole Fintype AsconVrf
open Common hiding right Block
open Sharp.Witness (In visits calls_visits)
/-- The sizes of lean.py. -/
abbrev sizes : Sizes :=
  { Salt := Bits (Fin 256), Sent := Unit, Key := Unit, D := Bits (Fin 256), binds := false, covers := true, counters := 2 ^ 32,
    num := 2 ^ (112 - 64) / 9, den := 2 ^ 64 }
section
variable (I : Type) (G : Gadget)
abbrev form := lean I G 136 sizes (.derived ()) 1
abbrev whole := leanHiding (form I G) ((), fun _ _ => ())
abbrev names := hashSystem (lean I G 136 sizes (.derived ()) 0) ((), fun _ _ => ()) Stmt.name
abbrev world := hashWorld I G 136 sizes
abbrev frame := hashFrame I (Pt.Ans (S := (form I G).S) (R := (form I G).R) (X := (form I G).X))
def error (q n : ℕ) : ℝ := n / 2 ^ 1044 + 4 * (q + 2 * n * nv (form I G).S (form I G).R : ℝ) ^ 2 / 2 ^ 256
/-- The premises on a frame, its two proofs and its oracles, for the Ascon VRF with hashed trees. -/
def Frames : Prop := let F := frame I G; let Γ := whole I G; let E := world I G
  Math.Steady E ∧ Quantum.Tabled E (fun _ => true) ∧ hashedSubjects.Loose Sum.isRight E ∧
  F.Renames (names I G) Γ hashedSubjects dress ∧ Law.Calls Sum.isRight F.keygen 0 ∧ (∀ pk, Law.Calls Sum.isRight (F.read pk) 0) ∧
  F.Honest Γ (offset · ≠ 0) ∧ F.Quiet Γ .none ∧ (∀ z, Γ.set Γ.start z = none) ∧
  (∀ s s', Γ.same s s' → s.pk = s'.pk ∧ s.x = s'.x) ∧ Γ.Hides Pt.law (error I G) ∧
  (∀ (B : Nizk.Asker _ _ F.St _ _ Prop) q n, B.Fits q n → Γ.slack E (Watch.none.run B) ≤ error I G q n) ∧
  G.Exact ∧ card G.Chal = 2 ^ 112 ∧ 256 ≤ 136 * G.τ ∧ card sizes.Salt = 2 ^ 256 ∧ card sizes.D = 2 ^ 256
theorem hides_at (c b : ℕ) (s : Sizes) (r) (ex : G.Exact) (h₁ : card s.Salt = 2 ^ 256) (h₂ : card s.D = 2 ^ 256) (h₃ : 256 ≤ c * G.τ) (h₄ : 109 ≤ b)
    (h₅ : b ≤ 128) (h₆ : card G.Chal = 2 ^ b) (h₇ : s.counters = 2 ^ 32) (h₈ : s.num = 2 ^ (b - 64) / 9) (h₉ : s.den = 2 ^ 64) :
    let F := lean I G c s (.derived r) 1
    (leanHiding F ((), fun _ _ => ())).Hides Pt.law fun q n => n / 2 ^ 1044 + 4 * (q + 2 * n * nv F.S F.R : ℝ) ^ 2 / 2 ^ 256 :=
  by
  intro F
  have H := leanHidesAt (lean I G c s (.derived r) 1) _ _ _ _ _ _ r b 9 ((directCases _ _).2 ((), fun _ _ => ())) ex (constraints I G.K).2.1
    rfl rfl (show (2 : ℝ) ^ 256 ≤ card s.Salt by rw [h₁]; norm_num) h₂
    (by simpa [← pow_mul] using Nat.pow_le_pow_right two_pos h₃) h₄ h₅ (by decide) le_rfl h₆ h₇ h₈ h₉
  unfold leanHiding
  exact H.1
theorem hides (ex : G.Exact) (ch : card G.Chal = 2 ^ 112) (τ : 256 ≤ 136 * G.τ) : (whole I G).Hides Pt.law (error I G) := by
  unfold error
  exact hides_at I G 136 112 sizes () ex (Real.card_bits 256) (Real.card_bits 256) τ (by omega) (by omega) ch rfl rfl rfl
theorem honest : (frame I G).Honest (whole I G) (offset · ≠ 0) :=
  ((framed I _ _ _ _ direct (·.elim) (·.elim) (fun _ => trivial) (fun _ => trivial) G _ _).2.2 _ _ _ _).2
theorem renames : (frame I G).Renames (names I G) (whole I G) hashedSubjects dress := fun σ s w => renamings.1 (form I G) _ _ _ _ _ _ _ _ σ s w rfl rfl rfl rfl
theorem slack {ε} (H : (whole I G).Hides Pt.law ε) (B : Nizk.Asker _ _ (frame I G).St _ _ Prop) (q n) (f : B.Fits q n) :
    (whole I G).slack (world I G) (Watch.none.run B) ≤ ε q n := ((watchCounts.1 _ _ _ _ _ _ _ B).1.symm ▸ H _ _ _ B q n f :)
theorem tabled : Quantum.Tabled (world I G) fun _ => true :=
  tabled_rom_all (Proof.whole_tabled (Proof.whole_random (law direct I)) fun _ => true) _
theorem loose : hashedSubjects.Loose Sum.isRight (world I G) :=
  (looseWorlds _ _ _ (Proof.whole_tabled (Proof.whole_random (law direct I)) fun _ => true)).1 _ _ _ _ _ hashedSubjects_law
theorem quiet : (frame I G).Quiet (whole I G) .none := ⟨fun _ => true, fun _ h => absurd rfl h, hash_keygen I, hash_read I⟩
theorem same (s s') (h : (whole I G).same s s') : s.pk = s'.pk ∧ s.x = s'.x := by rcases h with rfl | ⟨rfl, -⟩ <;> exact ⟨rfl, rfl⟩
theorem bits : card sizes.Salt = 2 ^ 256 ∧ card sizes.D = 2 ^ 256 := ⟨Real.card_bits 256, Real.card_bits 256⟩
theorem frames_of (ex : G.Exact) (ch : card G.Chal = 2 ^ 112) (τ : 256 ≤ 136 * G.τ) : Frames I G :=
  ⟨steady_of_tabled (tabled I G), tabled I G, loose I G, renames I G, isRight_eq ▸ hash_keygen I, isRight_eq ▸ hash_read I, honest I G, quiet I G,
    fun _ => rfl, same I G, hides I G ex ch τ, slack I G (hides I G ex ch τ), ex, ch, τ, bits⟩
/-- Players against two users, with a hash of an input, a call of the proof's oracles and of H′, a request, and a challenge or a call of P. -/
def Players : Prop :=
  (let A : (users (frame In G) 2 (names In G) Cipher.Dg).Tester := fun k => visits True [.inl (.inl (.inl (.inr (k 0, 0)))), .inl (.inl (.inr (.one (0 : Cipher.Dg)))),
      .inl (.inr ((k 1, 0), 0)), .inr (.inl (.act (.prove 0 0 ()))), .inr (.inr (1, 0))];
    Spends A 1 1 ∧ (∀ k, Law.Calls onChallenge (A k) 1) ∧ ∀ k, Law.Calls onOuter (A k) 1) ∧
  (let A : Caller direct (·.elim) (·.elim) (fun _ => trivial) (fun _ => trivial) 2 (names In G) := fun k => visits True [.inr (true, 0),
      .inl (.inl (.inl (.inl (.inr (k 0, 0))))),
      .inl (.inl (.inl (.inr (.one (0 : Cipher.Dg))))), .inl (.inl (.inr ((k 1, 0), 0))), .inl (.inr (.inl (.act (.prove 0 0 ())))), .inl (.inr (.inr (1, 0)))];
    A.Spends 1 1 1 1 1 1) ∧
  (let A : Judge direct (·.elim) (·.elim) (fun _ => trivial) (fun _ => trivial) 2 (names In G) := fun k => visits True [.inr (true, 0),
      .inl (.inl (.inl (.inl (.inr (k 0, 0))))),
      .inl (.inl (.inl (.inr (.one (0 : Cipher.Dg))))), .inl (.inl (.inr ((k 1, 0), 0))), .inl (.inr (.act (.prove 0 0 ())))];
    A.Spends 1 1 1 1 1)
theorem players_of : Players G := by
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;> exact fun _ => calls_visits le_rfl
end
theorem frames : Frames In (Crt.even 9 112) ∧ Players (Crt.even 9 112) :=
  have e := Crt.exact_sets (9, 112) (by decide)
  ⟨frames_of _ _ e.1 ((@Nat.card_eq_fintype_card _ (_)).symm.trans e.2.2.1) (show 256 ≤ 136 * 9 by omega), players_of _⟩
/-- The counts of the frame and of its proof, and a player on outputs with a hash of an input, a call of the proof's oracles and of H′, and a request. -/
def Counts (G : Gadget) : Prop := let L := form In G
  (∀ z, (Watch.none : Watch (Pt.Ans (S := L.S) (R := L.R) (X := L.X)) (frame In G).St (Proof L.ops)).salted z = []) ∧ (whole In G).Lawful 1 (np L.S L.R L.z) (nv L.S L.R) (nv L.S L.R) ∧
  (frame In G).Costs (Sum.elim points fun _ => false) 1 1 1 0 0 ∧
  let A : (users (frame In G) 2 (names In G) Cipher.Dg).Player Prop := fun k => visits True [.inl (.inl (.inl (.inr (k 0, 0)))),
    .inl (.inl (.inr (.one (0 : Cipher.Dg)))), .inl (.inr ((k 1, 0), 0)), .inr (.act (.prove 0 0 ()))];
  (∀ k, Law.Calls (below Sum.isRight) (A k) 1) ∧ (∀ k, Law.Calls Sum.isRight (A k) 1) ∧ (∀ k, Law.Calls onOuter (A k) 1) ∧
  ∀ k, Law.Calls (below (Sum.elim points fun _ => false)) (A k) 1
theorem counts_of (G : Gadget) : Counts G :=
  ⟨fun _ => rfl, leanLawful (form In G) _ _ _ _, point_costs (X := direct) (he := (·.elim)) (h₁ := fun _ => trivial) (h₂ := fun _ => trivial), fun _ => calls_visits le_rfl, fun _ => calls_visits le_rfl,
    fun _ => calls_visits le_rfl, fun _ => calls_visits le_rfl⟩
theorem counts : Counts (Crt.even 9 112) := counts_of _
attribute [local irreducible] NoDraw in
/-- The same players at a set of the crate. -/
def Crated : Prop :=
  ∃ u : Setting, u.Crate ∧ u.Wired ∧ Finite u.Lane ∧
    (let A : (users (aesFrame In (params In u)) 2 (aesSystem (params In u) Stmt.name 0) Cipher.Dg).Tester := fun k => visits True [.inl (.inl (.inl (.inr (k 0, 0)))),
        .inl (.inl (.inr (.inr (.inl (0, true, 0))))), .inl (.inr ((k 1, 0), 0)), .inr (.inl (.act (.prove 0 0 ()))), .inr (.inr (1, 0))];
      Spends A 1 1 ∧ (∀ k, Law.Calls onChallenge (A k) 1) ∧ ∀ k, Law.Calls onOuter (A k) 1) ∧
    (let A : Caller expand (AsconVrf.shared (params In u)) (Sum.rec (fun _ => Hop.noDraw_call _) (·.elim)) plain_stream plain_stream 2
        (aesSystem (params In u) Stmt.name 0) := fun k => visits True [.inr (true, 0),
        .inl (.inl (.inl (.inl (.inr (k 0, 0))))), .inl (.inl (.inl (.inr (.inr (.inl (0, true, 0)))))), .inl (.inl (.inr ((k 1, 0), 0))),
        .inl (.inr (.inl (.act (.prove 0 0 ())))), .inl (.inr (.inr (1, 0)))];
      A.Spends 1 1 1 1 1 1) ∧
    let A : Judge expand (AsconVrf.shared (params In u)) (Sum.rec (fun _ => Hop.noDraw_call _) (·.elim)) plain_stream plain_stream 2
        (aesSystem (params In u) Stmt.name 0) := fun k => visits True [.inr (true, 0),
      .inl (.inl (.inl (.inl (.inr (k 0, 0))))), .inl (.inl (.inl (.inr (.inr (.inl (0, true, 0)))))), .inl (.inl (.inr ((k 1, 0), 0))),
      .inl (.inr (.act (.prove 0 0 ())))];
    A.Spends 1 1 1 1 1
theorem crated : Crated := by
  obtain ⟨u, -, a, b, c⟩ := secretPremises.1 (9, 112, 136) (by simp)
  refine ⟨u, a, b, c, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> exact fun _ => calls_visits le_rfl
end Vrf.Symmetric.Many.Witness
