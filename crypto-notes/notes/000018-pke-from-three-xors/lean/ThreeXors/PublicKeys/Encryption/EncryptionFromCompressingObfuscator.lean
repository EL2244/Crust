import ThreeXors.PublicKeys.KeyEncapsulation.EncodingsOfPuncturedPrograms
import ThreeXors.PublicKeys.PathHiding.PathHidingFromObfuscator
import Foundations.Bits.Blocks
import Foundations.Circuit.MajoritySize
import Foundations.Prob.ShiftedCopies
import Foundations.Machines

/-! # Encryption from a compressing obfuscator

A pseudorandom generator and a perfectly correct compressing obfuscator, both computable in polynomial time, give a
polynomial-time encryption scheme that is secure against chosen ciphertexts (`exists_encryption_of_obfuscator`). The
obfuscator supplies the path-hiding encodings for the chain of programs. This joins the results on encryption that
Section 14.4 cites.

The scheme of the chain works on tuples, so we first show that numbering their bits does no harm. -/

open scoped Classical

noncomputable section

namespace Pke.Cca.System

variable {Ω PK R M C Ω' PK' R' C' : Type}

variable (E : System Ω PK R M C) (eΩ : Ω ≃ Ω') (eK : PK ≃ PK') (eR : R ≃ R') (eC : C ≃ C')

/-- The same scheme, with its coins, keys and ciphertexts carried to other types by bijections. -/
def rename : System Ω' PK' R' M C' where
  key ω := eK (E.key (eΩ.symm ω))
  enc pk m r := eC (E.enc (eK.symm pk) m (eR.symm r))
  dec ω c := E.dec (eΩ.symm ω) (eC.symm c)

variable {E eΩ eK eR eC}

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']

/-- Renaming preserves correctness. -/
theorem Correct.rename {δ : ℝ} (h : E.Correct δ) : (E.rename eΩ eK eR eC).Correct δ := by
  refine le_trans ?_ h
  rw [← law_bijective eΩ.symm.bijective, pr_law]
  exact Law.pr_mono _ fun ω ⟨m, r, bad⟩ => ⟨m, eR.symm r, by simpa [System.rename] using bad⟩

variable [Finite R] [Nonempty R] [Finite R'] [Nonempty R'] [Zero M] [DecidableEq C] [DecidableEq C']

/-- The game of the renamed scheme is the original game, for an adversary that translates what it sees and asks. -/
private theorem accept_rename {σ : Type} (A₁ : (C' → F2 × M) → PK' → (Fin 2 → M) × σ)
    (A₂ : (C' → F2 × M) → σ × C' → F2) (b : Fin 2) :
    (E.rename eΩ eK eR eC).accept A₁ A₂ b = E.accept (fun O pk => A₁ (fun q => O (eC.symm q)) (eK pk))
      (fun O p => A₂ (fun q => O (eC.symm q)) (p.1, eC p.2)) b := by
  rw [accept, accept, ← law_bijective (eΩ.symm.prodCongr eR.symm).bijective, pr_law]
  simp only [System.rename, Equiv.symm_apply_apply, Equiv.symm_apply_eq]
  rfl

/-- Renaming preserves security at no cost, if it only permutes the bits of keys and ciphertexts. -/
theorem Secure.rename [Bits PK] [Bits M] [Bits C] [Bits PK'] [Bits C'] {s : ℕ} {ε : ℝ} (h : E.Secure s ε)
    (hK : IsRenaming eK) (hC : IsRenaming eC) : (E.rename eΩ eK eR eC).Secure s ε := fun σ _ A₁ A₂ h₁ h₂ => by
  rw [accept_rename, accept_rename]
  exact h σ _ _ (h₁.proj hC.proj_symm .id hK.proj .id)
    (h₂.proj hC.proj_symm .id ((IsRenaming.refl σ).prodCongr hC).proj .id)

end Pke.Cca.System

set_option synthInstance.maxSize 4096

namespace Pke.Keys

open Pke.Path Unif
open scoped Crypto.PolyBd

/-- Two losses in a row, by the factors `W` and `a`, are bounded by one loss by a factor `X ≥ a W`. -/
theorem loss_le {a W X : ℕ} {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (pos : 0 < W) (le : a * W ≤ X) :
    a * (W * ε + δ) ≤ X * (ε + δ) :=
  calc _ ≤ a * (W * ε + W * δ) := by gcongr; exact le_mul_of_one_le_left hδ (by exact_mod_cast pos)
    _ = (a * W : ℕ) * (ε + δ) := by push_cast; ring
    _ ≤ _ := by gcongr

end Pke.Keys

namespace Pke.IndependentFactors

open Pke.Keys Pke.Path Unif

section Family
variable {α : Type} {e : α → Unif.Tree}

/-- A polynomial-time scheme on any spaces can be written on bit strings, with the same correctness and security. -/
private theorem exists_encryption_on_strings {Ω PK R C : α → Type} [∀ a, Bits (Ω a)] [∀ a, Coded (Ω a)]
    [∀ a, Coded (Idx (Ω a))] [∀ a, AddCommGroup (Ω a)] [∀ a, LinearBits (Ω a)] [∀ a, Finite (Ω a)] [∀ a, Bits (PK a)]
    [∀ a, Coded (PK a)] [∀ a, Coded (Idx (PK a))] [∀ a, AddCommGroup (PK a)] [∀ a, LinearBits (PK a)] [∀ a, Bits (R a)]
    [∀ a, Coded (R a)] [∀ a, Coded (Idx (R a))] [∀ a, AddCommGroup (R a)] [∀ a, LinearBits (R a)] [∀ a, Finite (R a)]
    [∀ a, Bits (C a)] [∀ a, Coded (C a)] [∀ a, Coded (Idx (C a))] [∀ a, AddCommGroup (C a)] [∀ a, LinearBits (C a)]
    [∀ a, DecidableEq (C a)] {E : ∀ a, Cca.System (Ω a) (PK a) (R a) F2 (C a)} (hΩ : PSpace e Ω) (hK : PSpace e PK)
    (hR : PSpace e R) (hC : PSpace e C) (key : PTime (ext e Ω) fun p => (E p.1).key p.2)
    (enc : PTime (ext e fun a => PK a × F2 × R a) fun p => (E p.1).enc p.2.1 p.2.2.1 p.2.2.2)
    (dec : PTime (ext e fun a => Ω a × C a) fun p => (E p.1).dec p.2.1 p.2.2) :
    ExistsUCca e fun a _ _ _ _ E' =>
      (∀ δ, (E a).Correct δ → E'.Correct δ) ∧ ∀ s ε, (E a).Secure s ε → E'.Secure s ε := by
  obtain ⟨ω, eΩ, hω, hΩ⟩ := hΩ.exists_rename
  obtain ⟨k, eK, hk, hK⟩ := hK.exists_rename
  obtain ⟨r, eR, hr, hR⟩ := hR.exists_rename
  obtain ⟨c, eC, hc, hC⟩ := hC.exists_rename
  refine ⟨ω, k, r, c, fun a => (E a).rename (eΩ a) (eK a) (eR a) (eC a), ?_, fun a =>
    ⟨fun _ h => h.rename, fun _ _ h => h.rename (hK.isRenaming a) (hC.isRenaming a)⟩⟩
  unfold Cca.System.rename
  exact ⟨hω, hk, hr, hc, by ptime [hK.fwd, key, hΩ.bwd], by ptime [hC.fwd, enc, hK.bwd, hR.bwd],
    by ptime [dec, hΩ.bwd, hC.bwd]⟩

/-- Polynomial-time generators and encodings give a polynomial-time scheme on strings, whose security is theirs up to a
polynomial factor `Z`. -/
private theorem exists_encryption_of_chain {n r₀ b₀ r₁ b₁ : α → ℕ}
    {S : ∀ a, Parts (n a) (3 * n a) (n a + 1) (Session (n a)) (V (r₀ a)) (V (b₀ a)) (V (r₁ a)) (V (b₁ a))}
    (h : Parts.Computed e S) (hr₀ : PTime e r₀) (hb₀ : PTime e b₀) (hr₁ : PTime e r₁) (hb₁ : PTime e b₁) :
    ∃ Z, PBound e Z ∧ ExistsUCca e fun a _ _ _ _ E => (S a).Correct 0 → E.Correct (1 / 2 ^ n a) ∧
      ∀ s ε, (S a).Secure ((s + 1) * Z a) ε → E.Secure s ((s + 1) * Z a * (ε + 1 / 2 ^ n a)) := by
  have seed := h.seed
  -- The reductions have size `c`, and `E` is the scheme of the chain, written on strings.
  obtain ⟨c, hc, small⟩ := h.exists_small (by ptime) (by ptime) (by ptime) (by ptime)
  obtain ⟨ω, k, r, t, E, hE, same⟩ := exists_encryption_on_strings (E := fun a => (S a).kem.system)
    (by ptime) (by ptime) (by ptime) (by ptime) h.kem.key (h.kem.system_enc (by ptime) (by ptime) (by ptime))
    (h.kem.system_dec (by ptime) (by ptime) (by ptime))
  have blocks : PSpace e fun a => Blocks (3 * n a + 1) (n a + 1) := by ptime
  have := (PTime.len blocks.idx).pbound
  have := (PTime.len h.session.idx).pbound
  have := seed.pbound
  -- `Z` covers both the loss in size and the loss in advantage of `system_secure`.
  refine ⟨fun a => 100 * (len (Blocks (3 * n a + 1) (n a + 1)) + len (Session (n a)) + 1) * (c a + 1) + 2 * c a +
    48 * (n a + 1), by ptime, ω, k, r, t, E, hE, fun a correct =>
    ⟨(same a).1 _ (system_correct correct), fun s ε secure σ _ A₁ A₂ h₁ h₂ => ?_⟩⟩
  refine ((same a).2 s _ (system_secure correct (small a) secure le_rfl
    (Nat.le.intro (k := s * (2 * c a) + (s + 1) * (48 * (n a + 1))) (by ring))) σ A₁ A₂ h₁ h₂).trans ?_
  have pos : 0 ≤ ε := secure.long.nonneg
  rw [mul_right_comm 48, mul_comm _ (s + 1 : ℝ)]
  gcongr
  exact_mod_cast Nat.le_add_left ..

end Family

variable {α : Type} {small : α → Unif.Tree} {l n : α → ℕ} {G : ∀ a, V (n a) → V (n a) × F2}

/-- **Encryption from a compressing obfuscator.** There is a polynomial `c`, which depends only on the generator `G` and
the number `l` of inputs, with the following property. Let `O` be a perfectly correct obfuscator for circuits of size
`s ≥ c`, whose own size `M` is at most `2^l / c`. Then there is a scheme that is as secure as `G` and `O`, up to a
factor `Z` that may be polynomial in `2^l`. -/
theorem exists_encryption_of_obfuscator (hl : PTime small l) (hn : PTime small n)
    (time : PTime (ext small fun a => V (n a)) fun p => G p.1 p.2) :
    ∃ c, PBound small c ∧ ∀ {α' : Type} {e : α' → Unif.Tree} (φ : α' → α) (_ : PTree e fun a => small (φ a))
      (_ : PBound e fun a => 2 ^ l (φ a)) {s r b M : α' → ℕ} {O : ∀ a, Obf (l (φ a)) (s a) (r a) (b a)}
      (_ : UObf e O M),
      ∃ Z, PBound e Z ∧ ExistsUCca e fun a _ _ _ _ E => c (φ a) ≤ s a → c (φ a) * M a ≤ 2 ^ l (φ a) → (O a).Errs 0 →
        E.Correct (1 / 2 ^ n (φ a)) ∧ ∀ S S' ε, Pseudorandom S ε (G (φ a)) → (O a).Hides S ε → (S' + 1) * Z a ≤ S →
          E.Secure S' ((S' + 1) * Z a * (ε + 1 / 2 ^ n (φ a))) := by
  -- Stretch the generator.
  obtain ⟨H, hH, T, hT, gens⟩ := Generators.exists_computed (ρ := fun a => 3 * n a) (s := fun a => n a + 1)
    (Ks := fun a => Session (n a)) hn (by ptime) (by ptime) (by ptime) time
  have session := hH.session.pAdd
  -- The punctured forms of Start and Step can be encoded by any obfuscator that saves the factors `c₀` and `c₁`.
  obtain ⟨c₀, hc₀, head⟩ := exists_ptime_path_hiding_encoding hl hn time (by ptime) (by ptime)
    (d := fun a => (3 * n a + 1) * (n a + 1)) (by ptime)
    (hH.head.punctured (d := fun a => (3 * n a + 1) * (n a + 1)) (by ptime) (by ptime) (by ptime))
  obtain ⟨c₁, hc₁, link⟩ := exists_ptime_path_hiding_encoding hl hn time (by ptime) (by ptime)
    (d := fun a => 3 * n a * (n a + 1)) (by ptime)
    (hH.link.punctured (d := fun a => 3 * n a * (n a + 1)) (by ptime) (by ptime) (by ptime))
  refine ⟨_, hc₀.add hc₁, fun φ hφ few s r b M O hO => ?_⟩
  -- Given the obfuscator, take the encodings `B₀` and `B₁`, and the scheme `E` of their chain.
  obtain ⟨r₀, b₀, B₀, hr₀, hb₀, hB₀, X₀, hX₀, head⟩ := head φ hφ few hO
  obtain ⟨r₁, b₁, B₁, hr₁, hb₁, hB₁, X₁, hX₁, link⟩ := link φ hφ few hO
  replace hH := hH.pull φ hφ
  replace hT := hT.pull φ hφ
  replace hn := hH.seed
  replace session := hH.session.pAdd
  obtain ⟨Z, hZ, ω, k, ρ, t, E, hE, system⟩ := exists_encryption_of_chain (S := fun a => parts (H (φ a)) (B₀ a) (B₁ a))
    ⟨hH, hB₀.simulated (by ptime) (by ptime) (by ptime), hB₁.simulated (by ptime) (by ptime) (by ptime)⟩ hr₀ hb₀ hr₁ hb₁
  refine ⟨fun a => (Z a + 1) * (T (φ a) + X₀ a + X₁ a + 1), by ptime, ω, k, ρ, t, E, hE, fun a large room errs => ?_⟩
  -- The encodings are perfectly correct, so the scheme is correct.
  obtain ⟨correct₀, hiding₀⟩ := head a (by omega) (le_trans (by gcongr; omega) room) errs
  obtain ⟨correct₁, hiding₁⟩ := link a (by omega) (le_trans (by gcongr; omega) room) errs
  obtain ⟨correct, secure⟩ := system a ⟨correct₀.simulated, correct₁.simulated⟩
  refine ⟨correct, fun S S' ε step hides size σ _ A₁ A₂ h₁ h₂ => ?_⟩
  -- `W` bounds the losses of the generators and of both encodings.
  obtain ⟨W, hW⟩ : ∃ W, W = T (φ a) + X₀ a + X₁ a + 1 := ⟨_, rfl⟩
  simp only [← hW] at size ⊢
  have pos : 0 ≤ ε := step.nonneg
  replace size : ((S' + 1) * Z a + 1) * W ≤ S := le_trans (Nat.le.intro (k := S' * W) (by ring)) size
  have cost {X : ℕ} (le : X ≤ W) : ((S' + 1) * Z a + 1) * X ≤ S := le_trans (by gcongr) size
  have loss {X : ℕ} (le : X ≤ W) : X * ε ≤ W * ε := by gcongr
  -- So all hypotheses of the chain hold with the advantage `W ε`.
  obtain ⟨tree, seeds, long⟩ := (gens (φ a)).2 ((S' + 1) * Z a) ε
    (step.mono (le_trans (Nat.le.intro (k := (S' + 1) * Z a * T (φ a) + 1) (by ring))
      (cost (X := T (φ a) + 1) (by omega))) le_rfl)
  have weaker := loss (X := T (φ a)) (by omega)
  refine (secure S' (W * ε) ⟨fun z => (tree z).mono le_rfl weaker, fun z => (seeds z).mono le_rfl weaker,
    long.mono le_rfl weaker, Encoding.Hiding.simulated fun x x' z agree => ?_,
    Encoding.Hiding.simulated fun x x' z agree => ?_⟩ σ A₁ A₂ h₁ h₂).trans ?_
  · exact (hiding₀ S _ ε step hides (cost (by omega)) x x' z agree).mono le_rfl (loss (by omega))
  · exact (hiding₁ S _ ε step hides (cost (by omega)) x x' z agree).mono le_rfl (loss (by omega))
  · rw [mul_assoc, mul_assoc]
    gcongr ?_ * ?_
    exact loss_le pos (by positivity) (by omega) (by gcongr; omega)

end Pke.IndependentFactors
