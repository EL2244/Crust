import ThreeXors.PuncturedKeys.AnyNotion.Notions
import ThreeXors.PublicKeys.Encryption.EncryptionFromCompressingObfuscator

/-! # From a compressing obfuscator

The obfuscator supplies the path-hiding encodings for the chain of programs. So a notion of security that holds for the
scheme of the chain (`FromChain`) can be achieved from a generator and a compressing obfuscator. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096

namespace Pke.Cca.Notion
open Pke.IndependentFactors Pke.Keys Pke.Path Unif

/-- The notion holds, with a polynomial loss, for the scheme of every polynomial-time chain whose generators and
encodings are secure. -/
def FromChain (P : Notion) : Prop := ∀ {α : Type} {e : α → Unif.Tree} {n r₀ b₀ r₁ b₁ : α → ℕ}
  {S : ∀ a, Parts (n a) (3 * n a) (n a + 1) (Keys.Session (n a)) (V (r₀ a)) (V (b₀ a)) (V (r₁ a)) (V (b₁ a))},
  Parts.Computed e S → PTime e r₀ → PTime e b₀ → PTime e r₁ → PTime e b₁ →
  ∃ Z, PBound e Z ∧ ∀ a, (S a).Correct 0 → ∀ (σ s : ℕ) (ε : ℝ), (S a).Secure σ ε → (s + 1) * Z a ≤ σ →
    P.Holds (S a).kem.system s ((s + 1) * Z a * (ε + 1 / 2 ^ n a))

variable {P : Notion}

/-- The scheme of the chain, written on strings. -/
theorem FromChain.on_strings (chain : P.FromChain) {α : Type} {e : α → Unif.Tree} {n r₀ b₀ r₁ b₁ : α → ℕ}
    {S : ∀ a, Parts (n a) (3 * n a) (n a + 1) (Keys.Session (n a)) (V (r₀ a)) (V (b₀ a)) (V (r₁ a)) (V (b₁ a))}
    (h : Parts.Computed e S) (hr₀ : PTime e r₀) (hb₀ : PTime e b₀) (hr₁ : PTime e r₁) (hb₁ : PTime e b₁) :
    ∃ Z, PBound e Z ∧ ExistsUCca e fun a _ _ _ _ E => (S a).Correct 0 → E.Correct (1 / 2 ^ n a) ∧
      ∀ s ε, (S a).Secure ((s + 1) * Z a) ε → P.Holds E s ((s + 1) * Z a * (ε + 1 / 2 ^ n a)) := by
  have seed := h.seed
  obtain ⟨Z, hZ, holds⟩ := chain h hr₀ hb₀ hr₁ hb₁
  -- Pad all four kinds of strings to one length B.
  have secrets : PSpace e fun a =>
      (Fin (3 * n a + 2) → V (n a)) × Rest (n a) (3 * n a) (n a + 1) (Keys.Session (n a)) (V (r₀ a)) (V (r₁ a)) := by
    ptime
  have keys : PSpace e fun a => Path.Key (3 * n a) (V (b₀ a)) (V (b₁ a)) := by ptime
  have coins : PSpace e fun a => V (3 * n a + 1) := by ptime
  have texts : PSpace e fun a => (Blocks (3 * n a + 1) (n a + 1) × F2) × V (n a) := by ptime
  obtain ⟨B, hB, long⟩ := ((((PTime.len secrets.idx).addNat (PTime.len keys.idx)).addNat (PTime.len coins.idx)).addNat
    (PTime.len texts.idx)).pbound.exists_ptime
  obtain ⟨E, hE, same⟩ := P.exists_on_strings (E := fun a => (S a).kem.system) secrets keys coins texts h.kem.key
    (h.kem.system_enc (by ptime) (by ptime) (by ptime)) (h.kem.system_dec (by ptime) (by ptime) (by ptime)) hB long
  refine ⟨fun a => (2 * B a + 4) * Z a, (((PBound.const 2).mul hB.pbound).add (.const 4)).mul hZ, B, B, B, B, E, hE,
    fun a correct => ⟨(same a).1 _ (system_correct correct), fun s ε secure => ?_⟩⟩
  -- Padding multiplies the loss by O(B).
  have loss : ((s + 1) * (2 * B a + 3) + 1) * Z a ≤ (s + 1) * ((2 * B a + 4) * Z a) :=
    Nat.le.intro (k := s * Z a) (by ring)
  refine P.mono ((same a).2 _ s _ (holds a correct _ _ ε secure loss) le_rfl) ?_
  have nonneg : 0 ≤ ε := secure.long.nonneg
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast loss) (by positivity)

variable {α : Type} {small : α → Unif.Tree} {l n : α → ℕ} {G : ∀ a, V (n a) → V (n a) × F2}

/-- There is a polynomial c, which depends only on the generator and the number of inputs, such that every perfectly
correct obfuscator that saves a factor c gives a scheme. -/
theorem FromChain.of_obfuscator (chain : P.FromChain) (hl : PTime small l) (hn : PTime small n)
    (time : PTime (ext small fun a => V (n a)) fun p => G p.1 p.2) :
    ∃ c, PBound small c ∧ ∀ {α' : Type} {e : α' → Unif.Tree} (φ : α' → α) (_ : PTree e fun a => small (φ a))
      (_ : PBound e fun a => 2 ^ l (φ a)) {s r b M : α' → ℕ} {O : ∀ a, Obf (l (φ a)) (s a) (r a) (b a)}
      (_ : UObf e O M),
      ∃ Z, PBound e Z ∧ ExistsUCca e fun a _ _ _ _ E => c (φ a) ≤ s a → c (φ a) * M a ≤ 2 ^ l (φ a) → (O a).Errs 0 →
        E.Correct (1 / 2 ^ n (φ a)) ∧ ∀ S S' ε, Pseudorandom S ε (G (φ a)) → (O a).Hides S ε → (S' + 1) * Z a ≤ S →
          P.Holds E S' ((S' + 1) * Z a * (ε + 1 / 2 ^ n (φ a))) := by
  -- Stretch the generator, and encode the programs Start and Step.
  obtain ⟨H, hH, T, hT, gens⟩ := Generators.exists_computed (ρ := fun a => 3 * n a) (s := fun a => n a + 1)
    (Ks := fun a => Keys.Session (n a)) hn (by ptime) (by ptime) (by ptime) time
  have session := hH.session.pAdd
  obtain ⟨c₀, hc₀, head⟩ := exists_ptime_path_hiding_encoding hl hn time (by ptime) (by ptime)
    (d := fun a => (3 * n a + 1) * (n a + 1)) (by ptime)
    (hH.head.punctured (d := fun a => (3 * n a + 1) * (n a + 1)) (by ptime) (by ptime) (by ptime))
  obtain ⟨c₁, hc₁, link⟩ := exists_ptime_path_hiding_encoding hl hn time (by ptime) (by ptime)
    (d := fun a => 3 * n a * (n a + 1)) (by ptime)
    (hH.link.punctured (d := fun a => 3 * n a * (n a + 1)) (by ptime) (by ptime) (by ptime))
  refine ⟨_, hc₀.add hc₁, fun φ hφ few s r b M O hO => ?_⟩
  -- Given the obfuscator, take the encodings B₀ and B₁, and the scheme E of their chain.
  obtain ⟨r₀, b₀, B₀, hr₀, hb₀, hB₀, X₀, hX₀, head⟩ := head φ hφ few hO
  obtain ⟨r₁, b₁, B₁, hr₁, hb₁, hB₁, X₁, hX₁, link⟩ := link φ hφ few hO
  replace hH := hH.pull φ hφ
  replace hT := hT.pull φ hφ
  replace hn := hH.seed
  replace session := hH.session.pAdd
  obtain ⟨Z, hZ, ω, k, ρ, t, E, hE, system⟩ := chain.on_strings (S := fun a => parts (H (φ a)) (B₀ a) (B₁ a))
    ⟨hH, hB₀.simulated (by ptime) (by ptime) (by ptime), hB₁.simulated (by ptime) (by ptime) (by ptime)⟩ hr₀ hb₀ hr₁ hb₁
  refine ⟨fun a => (Z a + 1) * (T (φ a) + X₀ a + X₁ a + 1), by ptime, ω, k, ρ, t, E, hE, fun a large room errs => ?_⟩
  -- The encodings are perfectly correct, so the scheme is correct.
  obtain ⟨correct₀, hiding₀⟩ := head a (by omega) (le_trans (by gcongr; omega) room) errs
  obtain ⟨correct₁, hiding₁⟩ := link a (by omega) (le_trans (by gcongr; omega) room) errs
  obtain ⟨correct, secure⟩ := system a ⟨correct₀.simulated, correct₁.simulated⟩
  refine ⟨correct, fun S S' ε step hides size => ?_⟩
  -- W bounds the losses of the parts.
  obtain ⟨W, hW⟩ : ∃ W, W = T (φ a) + X₀ a + X₁ a + 1 := ⟨_, rfl⟩
  simp only [← hW] at size ⊢
  have pos : 0 ≤ ε := step.nonneg
  replace size : ((S' + 1) * Z a + 1) * W ≤ S := le_trans (Nat.le.intro (k := S' * W) (by ring)) size
  have cost {X : ℕ} (le : X ≤ W) : ((S' + 1) * Z a + 1) * X ≤ S := le_trans (by gcongr) size
  have loss {X : ℕ} (le : X ≤ W) : X * ε ≤ W * ε := by gcongr
  -- So all hypotheses of the chain hold with the advantage W ε.
  obtain ⟨tree, seeds, long⟩ := (gens (φ a)).2 ((S' + 1) * Z a) ε
    (step.mono (le_trans (Nat.le.intro (k := (S' + 1) * Z a * T (φ a) + 1) (by ring))
      (cost (X := T (φ a) + 1) (by omega))) le_rfl)
  have weaker := loss (X := T (φ a)) (by omega)
  refine P.mono (secure S' (W * ε) ⟨fun z => (tree z).mono le_rfl weaker, fun z => (seeds z).mono le_rfl weaker,
    long.mono le_rfl weaker, Encoding.Hiding.simulated fun x x' z agree => ?_,
    Encoding.Hiding.simulated fun x x' z agree => ?_⟩) ?_
  · exact (hiding₀ S _ ε step hides (cost (by omega)) x x' z agree).mono le_rfl (loss (by omega))
  · exact (hiding₁ S _ ε step hides (cost (by omega)) x x' z agree).mono le_rfl (loss (by omega))
  · rw [mul_assoc, mul_assoc]
    gcongr ?_ * ?_
    exact loss_le pos (by positivity) (by omega) (by gcongr; omega)

end Pke.Cca.Notion
