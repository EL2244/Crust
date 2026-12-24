import PlantedXor.ChosenCiphertexts.OnStrings
import PlantedXor.ChosenCiphertexts.Parameters
import PlantedXor.Scheme.Secrets
import PlantedXor.Statements

/-!
# Security against chosen ciphertexts (Corollary 10.6)

The paper obtains this from a general theorem of Kitagawa, Matsuda and Tanaka. Here we take a direct route, which is open
because Theorem 10.1 holds for arrays that are much taller than wide.

1. `Sealing`: with more extra rows, Alice recovers Bob's secret and can check that his ciphertext is well formed.
2. `Encapsulation`: Bob seals the seed of a planted XOR, which supplies a tag and a session key.
3. `Hiding`, `SessionKey`: the session key looks uniform to someone who can open every encapsulation with another tag.
4. `Wrapping`: the session key masks the message and authenticates the ciphertext, so that this person can play the game.
5. `Simulation`, `Circuits`, `Algorithms`: the game is then just an efficient test of that person's view.

The first three steps end in `Suitable.exists_kem` below, and the last two in `exists_cca_scheme`.
-/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Filter

set_option synthInstance.maxSize 2048

variable {δ : ℝ} {S : ℕ → Shape} {M L : ℕ → ℕ}

theorem Shape.kem_efficient {secret : ∀ n, Law (Str (S n).J)} {seed : ∀ n, Law (S n).Seed}
    {unpack : ∀ n, (S n).Seed → Str (M n)} (hS : PTime enc S) (hM : PTime enc M) (hL : PTime enc L)
    (hsecret : PSample enc secret) (hseed : PSample enc seed)
    (hunpack : PTime (ext enc fun n => (S n).Seed) fun x => unpack x.1 x.2) :
    TagKEM.IsEfficient fun n => (S n).kem (L n) (secret n) (seed n) (unpack n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  iterate 4 ptime [PSpace.matrix]
  all_goals
    dsimp only [Shape.kem]
    ptime

/-- **The encapsulation,** for session keys of any polynomial length. It is efficient and sound, and its session key looks
uniform and independent of all that is known with the punctured key. -/
theorem Suitable.exists_kem (h : Suitable δ S) (hL : PTime enc L) :
    ∃ (M : ℕ → ℕ) (K : ∀ n, (S n).KEM (M n) (L n))
      (known : ∀ n, Law (((S n).PublicKey (M n) (L n) × (S n).SecretKey (M n) (L n)) × (S n).Tag × (S n).Sealed)),
      TagKEM.IsEfficient K ∧ (∀ n, (K n).Sound (1 / 2 ^ n)) ∧
        ∃ top, Connected δ top Along (fun x => (K x.n).view) fun x => (known x.n).prod (unif _) := by
  obtain ⟨hS, weight, side, low, rows⟩ := h
  obtain ⟨M, hM, many, table⟩ := exists_table δ (g := fun n => (S n).t * (S n).t + (S n).t) (by ptime) hL weight
  obtain ⟨top, rows, named, pad⟩ := (rows.and table).exists
  obtain ⟨secret, hsecret, light, secrets⟩ := exists_secrets (Shape.ptime_J hS) (Shape.ptime_t hS) ptime_digitAt side
  obtain ⟨seed, unpack, hseed, hunpack, seeds⟩ := exists_seeds hM (Shape.ptime_t hS)
  refine ⟨M, fun n => (S n).kem (L n) (secret n) (seed n) (unpack n), fun n => (S n).known (M n) (L n) (secret n),
    Shape.kem_efficient hS hM hL hsecret hseed hunpack,
    fun n => Shape.kem_sound _ _ _ (weight n ▸ digitAt_pos n) (low n) (light n) (weight n ▸ le_digitAt n), top, ?_⟩
  have hn : PTree code fun a : Tabled δ top Along => enc a.sizes.n := Tabled.ptime_n
  have alike := kem_alike (hS.pull _ hn) (hM.pull _ hn) (hL.pull _ hn) (hsecret.pull _ hn) (hseed.pull _ hn)
    (unpack := fun a : Tabled δ top Along => unpack a.sizes.n) (hunpack.pull _ (PTree.ext_map (e := enc) hn _))
  refine alike (fun a => ?_) (named.mono fun a named => ?_) rows pad
  · rw [← a.digitAt_eq]
    exact secrets _
  · rw [← a.digitAt_eq, ← weight]
    exact seeds _ (many _) named

/-- **Corollary 10.6.** -/
theorem chosen_ciphertext_security : ChosenCiphertextSecurity := by
  intro δ pos lt
  obtain ⟨S, suitable⟩ := exists_suitable δ
  have hS := suitable.computed
  obtain ⟨L, derive, hL, hderive, uniform⟩ :=
    exists_derive (Tag := fun n => (S n).Tag) (Sealed := fun n => (S n).Sealed) (by ptime) (by ptime [PSpace.matrix])
  obtain ⟨M, K, known, hK, sound, top, hidden⟩ := suitable.exists_kem hL
  obtain ⟨p, s, c, E, efficient, correct, circuits, algorithms⟩ :=
    exists_cca_scheme hK sound known (fun n => (uniform n).symm) hL hderive
  obtain ⟨α, hα, half, fools_circuits, fools_algorithms⟩ :=
    Connected.ensembles (μ := fun n => (K n).view) (ν := fun n => (known n).prod (unif _)) hidden pos lt (hK.views hL)
  exact ⟨α, hα, half, p, s, c, E, efficient, correct, circuits ∘ fools_circuits, algorithms ∘ fools_algorithms⟩

end PlantedXor
