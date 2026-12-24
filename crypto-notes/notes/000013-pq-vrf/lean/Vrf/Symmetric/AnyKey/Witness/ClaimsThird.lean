import Vrf.Symmetric.AnyKey.Main
/-! # Pin: hashed trees under any key, written out -/
noncomputable section
namespace Vrf.Symmetric.AnyKey.Witness
open Classical Vrf.Core Vole AsconVrf Fintype
open Common hiding beside right
/-- The four games, for h classical calls and for q quantum queries in d layers, with the bounds c h m and u W for m claims,
where W n is the work with n further calls. -/
def FourGames {Q : Type} {R : Q → Type} (S : Verifier Q R) (E : Env Q R) (T : S.Truth) (μ : PMF S.Out) (c : ℕ → ℕ → ℝ)
    (u : (ℕ → ℝ) → ℕ → ℝ) : Prop :=
  let games (fits : {Q' α : Type} → {R' : Q' → Type} → (Q' → Bool) → Prog Q' R' α → Prop) (W : ℕ → ℝ) (b : ℕ → ℝ) :=
    (∀ m A, fits (fun _ => true) (A ()) → Short m A → S.wrong E T A ≤ b m) ∧ (∀ A, fits (fun _ => true) (A ()) → S.forks E A ≤ b 2) ∧
    (∀ target A (p : ℝ), fits (fun _ => true) (A ()) → 0 ≤ p → (∀ k x, mass μ (target k x) ≤ p) → S.hits E target A ≤ W 1 * p) ∧
    ∀ m N χ want (A : S.Owner m N) (ε : ℝ), fits Sum.isLeft (A ()) → 0 ≤ ε → (∀ x, mass χ {xs | ∃ i, xs i = x} ≤ ε) →
      S.steers E χ want A ≤ S.allowed E χ want A μ + b m + √(W 0 * ε)
  (∀ h : ℕ, games (fun a p => Law.Calls a p h) (fun n => h + n) (c h)) ∧
  ∀ q d h : ℕ, let W (n : ℕ) : ℝ := (√(h + n : ℕ) + 2 * √(q * d)) ^ 2; games (fun a p => Qrom.Counted a a 1 q d h p) W (u W)
theorem fourGames {Q : Type} {R : Q → Type} {S : Verifier Q R} {E T μ b c u} (a : AnyKey S E T μ b) (hc : ∀ h, b (.classical h) = c h)
    (hu : ∀ q d h, b (.quantum q d h) = u (Effort.quantum q d h).work) : FourGames S E T μ c u :=
  ⟨fun h => hc h ▸ ⟨a.wrong (.classical h), a.forks (.classical h), a.hits (.classical h), a.steers (.classical h)⟩,
    fun q d h => by
      have e := hu q d h
      have := And.intro (a.wrong (.quantum q d h)) (And.intro (a.forks (.quantum q d h)) (And.intro (a.hits (.quantum q d h)) (a.steers (.quantum q d h))))
      rw [e] at this; exact this⟩
/-- At each listed set: both salts with digests, and each running transcript, with the bounds as numbers. -/
def HashedWritten : Prop := ∀ (In : Type) (G : Gadget) (c b : ℕ) (s : Sizes) co, let F := lean In G c s co 0
  F.toForm.Page b → F.toForm.Ground b → (∃ y ∈ Count.sets, F.Shaped y) →
  let E := withOuter In (hashWorld In G c s); let T := (hashFrame In _).truth.hashed _; let v := nv F.S F.R
  let digests (name : St In → St In) := FourGames (hashedBy In G c s co name).toVerifier E T (unif Cipher.Dg)
    (fun h m => let N : ℝ := h + ((m + 1) * v : ℕ); 1.03 * N / 2 ^ 128 + 7 * N ^ 2 / 2 ^ 256 + (h + (2 * m : ℕ)) / 2 ^ 141)
    fun W m => let N := W ((m + 2) * v)
      N / 2 ^ 134 + (1 + 8 * N ^ 2 / 2 ^ 256) ^ 4 * N * (√(1 / 2 ^ 128) + (4 : ℕ) * √N / √(2 ^ 256)) ^ 2 + W (2 * m) / 2 ^ 141
  (2 ^ 256 ≤ card s.Salt → digests Stmt.name ∧ digests id) ∧
  ∀ e, FourGames (scripted In G c s co e).toVerifier E T (unif Cipher.Dg)
    (fun h m => (h + ((m + 2) * v : ℕ)) / 2 ^ 128 + (h + (2 * m : ℕ)) / 2 ^ 141) fun W m => W ((m + 2) * v) / 2 ^ 128 + W (2 * m) / 2 ^ 141
theorem hashedWritten : HashedWritten := fun In G c b s co p g y =>
  have a := hashed In G c b s co p g y
  ⟨fun z => ⟨fourGames (a.1 z _ (.inl rfl)) (fun _ => rfl) fun _ _ _ => rfl, fourGames (a.1 z _ (.inr rfl)) (fun _ => rfl) fun _ _ _ => rfl⟩,
    fun e => fourGames (a.2 e) (fun _ => rfl) fun _ _ _ => rfl⟩
end Vrf.Symmetric.AnyKey.Witness
