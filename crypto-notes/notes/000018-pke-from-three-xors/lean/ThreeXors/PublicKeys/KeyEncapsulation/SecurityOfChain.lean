import ThreeXors.PublicKeys.KeyEncapsulation.HiddenBranch
import ThreeXors.PublicKeys.KeyEncapsulation.MakingBlocksUniform
import ThreeXors.PublicKeys.KeyEncapsulation.SimulationOfChain

/-! # The chain is secure

The capsule and the session key look uniform, even given the public key and the last key punctured at the capsule
(`real_indist_ideal`). This is a form of the second claim on encryption in Section 14.4. The proof simulates all
programs, makes the blocks and the last tag uniform, and undoes the simulations. The punctured key answers all other
decapsulation queries, which gives the security of the encapsulation (`kem_secure`). -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.Path.Parts

variable {n ρ s : ℕ} {Ks R₀ E₀ R₁ E₁ : Type} [AddCommGroup Ks] [Finite Ks] [Bits Ks] [LinearBits Ks] [Finite R₀]
  [Nonempty R₀] [Finite R₁] [Nonempty R₁] {S : Parts n ρ s Ks R₀ E₀ R₁ E₁} [Bits E₀] [Bits E₁] {σ σ' c : ℕ} {ε δ η : ℝ}

/-- The sum of the advantages in all hybrids. Here `ε` is the advantage against a generator or a simulation, `δ` is the
error of an encoding, and `η` is the distance in the leftover hash lemma. -/
noncomputable def loss (n ρ s : ℕ) (ε δ η : ℝ) : ℝ :=
  (4 * ρ + 12) * ε + 2 * (ρ + 2) * δ + 2 / 2 ^ n + 2 * (ρ + 2) / 2 ^ s + η

/-- The coins of the last hybrids: those of `hybrid`, and a uniform last tag. -/
private abbrev Coins (n ρ s : ℕ) (Ks R₀ R₁ : Type) : Type :=
  (Advice n ρ s Ks R₀ R₁ × (Fin (ρ + 2) → V n)) × Tag ρ s Ks

omit [LinearBits Ks] in
/-- The simulations of Step are turned back into real encodings. -/
private theorem view_indist_honest (secure : S.Secure σ ε) :
    (law fun p : Coins n ρ s Ks R₀ R₁ => S.view p.1.1.1 p.1.1.2.1 (fun i => whole (p.1.2 i)) p.1.1.2.2 p.2)
      ≈[σ, (ρ + 1) * ε] law fun p : Coins n ρ s Ks R₀ R₁ => S.honest p.1.1.1 p.1.1.2.1 p.1.2 p.1.1.2.2 p.2 := by
  have links : IsPart (fun p : Coins n ρ s Ks R₀ R₁ => p.1.1.2.1.2.2)
      fun p r' => (((p.1.1.1, (p.1.1.2.1.1, p.1.1.2.1.2.1, r'), p.1.1.2.2), p.1.2), p.2) := {}
  exact links.indist fun p => (honest_indist_view secure _ _ _ _ _ _).symm

/-- The simulation of Start is turned back into a real encoding, by way of the hidden branch. After this the sender's
secret is not used. -/
private theorem honest_indist_key (secure : S.Secure σ ε) (small : S.Small c) (pos : 0 < s) (hσ : σ' + 2 * c ≤ σ)
    (hη : 0 ≤ η) (long : (2 : ℝ) ^ n ≤ 4 * η ^ 2 * 2 ^ (ρ + 1)) :
    (law fun p : Coins n ρ s Ks R₀ R₁ => S.honest p.1.1.1 p.1.1.2.1 p.1.2 p.1.1.2.2 p.2) ≈[σ', 5 * ε + η]
      law fun p : Coins n ρ s Ks R₀ R₁ => S.challenge p.1.2 p.1.1.2.1 p.1.1.2.2 p.2.2 := by
  have head : IsPart (fun p : Coins n ρ s Ks R₀ R₁ => (p.1.1.1, p.1.1.2.1.1, p.1.1.2.1.2.1))
      fun p q => (((q.1, (q.2.1, q.2.2, p.1.1.2.1.2.2), p.1.1.2.2), p.1.2), p.2) := {}
  refine head.indist fun ⟨⟨⟨_, ω, y⟩, k⟩, t⟩ => ?_
  have step := headSim_indist secure small pos hσ hη long (k 0) (k, y, t)
  rw [← law_snd (Ξ := V (ρ + 1)) fun p : _ × R₀ => S.headBox.enc (0, k 0, p.1) p.2] at step
  let v := S.challenge k ω y t.2
  exact step.map_proj (f := fun e => ((e, v.1.2), v.2)) (by fun_prop)

omit [Bits Ks] [LinearBits Ks] in
/-- The coins that are still used at the end are uniform: those of key generation, the capsule and the session key. -/
private theorem law_drop : (law fun p : Coins n ρ s Ks R₀ R₁ => (((p.1.2, p.1.1.2.1), p.1.1.2.2), p.2.2)) = unif _ :=
  law_fst_of_bijective
    (e := fun p : Coins n ρ s Ks R₀ R₁ => ((((p.1.2, p.1.1.2.1), p.1.1.2.2), p.2.2), p.1.1.1, p.2.1))
    (Function.bijective_iff_has_inverse.2
      ⟨fun q => (((q.2.1, q.1.1.1.2, q.1.1.2), q.1.1.1.1), q.2.2, q.1.2), fun _ => rfl, fun _ => rfl⟩)

/-- **The capsule and the session key look uniform**, given the public key and the last key punctured at the capsule.
The hypothesis `long` says that the sender's secret is long enough to extract a seed from it. -/
theorem real_indist_ideal (secure : S.Secure σ ε) (correct : S.Correct δ) (small : S.Small c) (pos : 0 < s)
    (hσ : σ' + 2 * c ≤ σ) (hη : 0 ≤ η) (long : (2 : ℝ) ^ n ≤ 4 * η ^ 2 * 2 ^ (ρ + 1)) :
    (law fun p : ((Fin (ρ + 2) → V n) × Rest n ρ s Ks R₀ R₁) × V (ρ + 1) =>
      let out := S.walk (S.key p.1.1 p.1.2) p.2
      S.challenge p.1.1 p.1.2 out.1 out.2.2) ≈[σ', loss n ρ s ε δ η]
    law fun p : (((Fin (ρ + 2) → V n) × Rest n ρ s Ks R₀ R₁) × Blocks (ρ + 1) s) × Ks =>
      S.challenge p.1.1.1 p.1.1.2 p.1.2 p.2 := by
  have le : σ' ≤ σ := by omega
  have le' : σ' + c ≤ σ := by omega
  -- Make the blocks uniform, one at a time.
  have blocks := Indist.chain (n := ρ + 1)
    (H := fun j => law fun p : Advice n ρ s Ks R₀ R₁ × (Fin (ρ + 2) → V n) =>
      S.hybrid j p.1.1 p.1.2.1 p.1.2.2 fun i => whole (p.2 i))
    fun j hj => hybrid_succ secure small le' ⟨j, hj⟩
  -- Before that, simulate all programs. After it, make the last tag uniform, and restore the encodings of Step and then
  -- of Start.
  have chain := (((((real_indist_hybrid secure correct).mono le le_rfl).trans blocks).trans
    (hybrid_last secure small le')).trans ((view_indist_honest secure).mono le le_rfl)).trans
    (honest_indist_key secure small pos hσ hη long)
  -- What is left is the ideal view, and the advantages add up to `loss`.
  rw [← law_comp law_drop fun p => S.challenge p.1.1.1 p.1.1.2 p.1.2 p.2]
  refine chain.mono le_rfl (le_of_eq ?_)
  simp only [loss]
  push_cast
  ring

/-- The session key looks uniform to circuits that may decapsulate every other capsule. The reduction answers each query
with the punctured key, using `c` gates. -/
theorem kem_secure (secure : S.Secure σ ε) (correct : S.Correct δ) (small : S.Small c) (pos : 0 < s)
    (hσ : σ' * (c + 1) + 2 * c ≤ σ) (hη : 0 ≤ η) (long : (2 : ℝ) ^ n ≤ 4 * η ^ 2 * 2 ^ (ρ + 1)) :
    S.kem.Secure σ' (loss n ρ s ε δ η) := by
  -- The punctured key answers all queries that the oracle of the game answers.
  let O (y : Blocks (ρ + 1) s) (L : Fin ((ρ + 1) * s) → V n) (q : Blocks (ρ + 1) s) : F2 × Ks :=
    if q = y then 0 else (1, (S.cutPrf (cut (flat y) L 0) q).1.2)
  have oracle (k y) : O y (S.tree.leaving k (flat y)) = fun q => if q = y then 0 else (1, (S.prf k q).1.2) :=
    funext fun q => ite_congr rfl (fun _ => rfl) fun ne => by rw [cutPrf_cut_leaving k 0 ne]
  -- So a distinguisher that holds it can run the oracle circuit.
  have step := (real_indist_ideal secure correct small pos hσ hη long).oracle (s := σ')
    (O := fun v => O v.2.1 v.2.2.1) (f := fun v => (v.1, v.2.1, v.2.2.2))
    (small.oracle.comp_proj (f := fun p : View n ρ s Ks E₀ E₁ × Blocks (ρ + 1) s => ((p.1.2.1, p.1.2.2.1), p.2))
      (by fun_prop)) (IsProj.hasCirc (s := 0) (by fun_prop)) le_rfl
  rw [law_prod (Ω := Ks)] at step
  simp only [law_map, challenge, oracle] at step
  exact ⟨law fun p : ((Fin (ρ + 2) → V n) × Rest n ρ s Ks R₀ R₁) × Blocks (ρ + 1) s =>
    (O p.2 (S.tree.leaving (p.1.1 (Fin.last _)) (flat p.2)), S.key p.1.1 p.1.2, p.2), step⟩

end Pke.Path.Parts
