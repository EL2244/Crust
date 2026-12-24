import EitherKEM.Companions.Failures
import EitherKEM.LWE.Failures
/-!
# The scheme is small, and it works (Table 1 and Section 7.3)

EitherKEM cannot fail unless a component fails.
-/
noncomputable section
namespace EitherKEM
open Classical Sum ShannonKEM.KEM
open ShannonKEM (Bits)
variable {L : Level}

theorem sizes : Sizes := by
  simp only [Sizes, Level.HasSizes, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, abs_lt]
  norm_num [level1, level3, level5, Level.code, Level.n, Level.ℓA, quantumLevel1, quantumLevel3, quantumLevel5,
    shannonKEM1, shannonKEM3, shannonKEM5, ShannonKEM.code1, ShannonKEM.code3, ShannonKEM.code5, Params.ℓA, Params.ℓB,
    Params.fill, OneInstance.set₁, OneInstance.set₂, OneInstance.set₃, OneInstance.ℓB]

theorem shannon_rarely_fails (listed : L ∈ levels) (X : L.Implementation) (σ x) :
    (unif L.Hash).pr (¬ X.shannonKEM.Agrees · σ x) ≤ L.δ₁ := by
  have : L.Listed := ⟨listed⟩
  refine (Law.pr_mono _ fun H => mt fun ⟨sk, generated, decrypts, same⟩ => ?_).trans
    (Companions.shannonKEM_rarely_fails L X.shannon σ x)
  have core (pk ct) : X.shannon.relabel pk (X.shannon.relabel pk ct) = ct :=
    funext fun _ => CharTwo.add_cancel_right ..
  have point : Params.saltOf (Params.encrypt H (Params.publicKey H sk) x) ⧺ x ∘ inr = x := elim_comp_inl_inr x
  refine ⟨Params.publicKey H sk, congrArg (Option.map _) generated, ?_⟩
  simp only [Level.Implementation.shannonKEM, generated, Option.elim_some, same]
  simp only [Params.Implementation.encaps, core, Params.Implementation.recover, decrypts, point, ite_true,
    Option.isSome_some]

theorem lwe_rarely_fails (listed : L ∈ levels) (X : L.Implementation) (σ x) :
    (unif L.Hash).pr (¬ X.lweKEM.Agrees · σ x) ≤ L.δ₂ := by
  have : L.Listed := ⟨listed⟩
  have agrees (H) (decrypts : L.decrypt (L.expand H σ) (L.encrypt H (L.publicKey H (L.expand H σ)) x).2 = x) :
      X.lweKEM.Agrees H σ x :=
    ⟨_, rfl, by simp only [X.encaps_eq, X.decaps_eq, X.relabel_relabel, decrypts, ite_true]⟩
  -- The key and the matrix do not depend on the sender's randomness, so we draw that last.
  refine (Law.pr_mono _ fun H => mt (agrees H)).trans (L.coinsRegion.isPart.pr_le fun H => ?_)
  have secret (i) : (L.expand H σ).vectors i ∈ L.lwe.Ω := by rw [L.expand_eq]; exact LWE.vectorsOf_secret _ i
  refine le_of_eq_of_le ?_ (LWE.decrypt_rarely_fails (L.matrix H (L.expand H σ).seed) secret x)
  rw [← pr_unif_comp (law_apply (K := fun _ => Bits L.CoinPosition) ((L.expand H σ).seed, x))]
  simp only [Level.expand_write _ L.coinsRegion _ (by simp), Level.matrix_write _ L.coinsRegion _ (by simp),
    L.encrypt_eq, Region.read_write, Level.publicKey, LWE.keyFor, elim_comp_inl]

/-- For every hash function and every key, EitherKEM works if both components do. -/
theorem agrees_of_components (X : L.Implementation) (H σ x) :
    X.shannonKEM.Agrees H σ.1 x.1 ∧ X.lweKEM.Agrees H σ.2 x.2 → X.eitherKEM.Agrees H σ x :=
  fun ⟨⟨pk₁, key₁, same₁⟩, pk₂, key₂, same₂⟩ =>
    ⟨pk₁ ⧺ pk₂, by simp [Level.Implementation.eitherKEM, hybrid, key₁, key₂, same₁, same₂, funext_iff]⟩

theorem rarely_fails : RarelyFails := fun _ listed X σ x =>
  (Law.pr_le_add _ fun H fails => not_and_or.1 (mt (agrees_of_components X H σ x) fails)).trans
    (add_le_add (shannon_rarely_fails listed X σ.1 x.1) (lwe_rarely_fails listed X σ.2 x.2))

end EitherKEM
