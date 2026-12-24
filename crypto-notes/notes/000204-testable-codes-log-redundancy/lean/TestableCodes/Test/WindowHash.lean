import Shared.Algebra.Counting.RandomMatrix
import Shared.LinearAlgebra.Rank
import TestableCodes.Construction

/-!
# Hashing through a random window (Section 7)

The test picks a random window, and hashes the part of each label that shows in it to `K` bits, by a random linear map.
Any two labels differ in almost every window. So two positions rarely land in the same bucket, and the hash is usually
surjective.

The paper's hash is affine. Its constant term only renames the buckets, so we leave it out and read a uniform bucket.
-/

noncomputable section

namespace TestableCodes
open Matrix

/-- The random choices of the test. A type and an element `g` select the window. Each of the `K` bits of the hash then
selects one bit of every symbol in the window, and adds them up. -/
abbrev Seed (F : Type) [Field F] (ν K : ℕ) := WindowType × G F ν × (Fin K → (Fin 3 → F) → F)

namespace Labels
variable {F : Type} [Field F] [Fintype F] [Alphabet F] {r ν n K : ℕ} {δ : ℝ} {Λ : LocalCodes F r δ} (Z : Labels Λ ν n)

/-! ## The hash -/

/-- The hash with a given seed. -/
def windowHash (K : ℕ) (seed : Seed F ν K) : Hash K n := .of fun i => Z.windowForm seed.1 seed.2.1 (seed.2.2 i)

/-- **The random hash of Theorem 7.1** has a uniform seed, and is conditioned on being surjective. -/
def randomHash (K : ℕ) : Law (Hash K n) := (law (Z.windowHash K)).cond fun φ => Function.Surjective (φ *ᵥ ·)

/-- A bucket is a parity check, because its indicator has degree `K` and depends on one window. -/
theorem bucket_mem_checks (seed : Seed F ν K) (y : Fin K → F₂) : bucket (Z.windowHash K seed) y ∈ Z.checks K := by
  obtain ⟨t, g, c⟩ := seed
  exact Z.localChecks_le t g (bucket_mem_reedMuller (fun i => ⟨_, (Z.range_windowForm t g).le ⟨c i, rfl⟩⟩) y)

/-- Given the window, the rows of the hash are independent, and uniform among the linear forms that it shows. -/
theorem pr_windowHash (E : Hash K n → Prop) :
    (law (Z.windowHash K)).pr E = (unif WindowType).ex fun t => (unif (G F ν)).ex fun g =>
      (unif (Fin K → Z.forms (window t g))).pr fun ψ => E (.of fun i => ψ i) := by
  simp only [pr_law, pr_unif_prod]
  refine Law.ex_congr _ fun t => Law.ex_congr _ fun g => ?_
  -- A surjective linear map takes the uniform law to the uniform law.
  let form := (Z.windowForm t g).codRestrict (Z.forms (window t g)) fun c => (Z.range_windowForm t g).le ⟨c, rfl⟩
  have onto : Function.Surjective form := fun a => ((Z.range_windowForm t g).ge a.2).imp fun _ => Subtype.ext
  have uniform := law_of_surjective (form.toAddMonoidHom.compLeft (Fin K)) onto.comp_left
  exact pr_unif_comp uniform fun ψ => E (.of fun i => ψ i)

/-! ## In a window where some label is nonzero -/

section
variable {W : Set (G F ν)} {g : G F ν} {z : Position n}

/-- If the label of `z` is nonzero in the window, then the bucket of `z` is uniform. -/
theorem pr_hash_eq_zero (hg : g ∈ W) (nonzero : Z.label z g ≠ 0) :
    ((unif (Fin K → Z.forms W)).pr fun ψ => hash ψ z = 0) = 1 / 2 ^ K := by
  let value : (Fin K → Z.forms W) →+ Fin K → F₂ := .mk' (hash · z) fun _ _ => funext fun _ => add_dotProduct ..
  have every_bit (b : F₂) : ∃ a : Z.forms W, a.1 ⬝ᵥ z = b := by
    obtain ⟨c, hc⟩ := FiniteField.exists_trace_mul_eq F₂ nonzero b
    exact ⟨⟨Z.bit g c, Z.bit_mem_forms hg c⟩, by rw [bit_dotProduct, mul_comm, hc]⟩
  have onto : Function.Surjective value := Function.Surjective.comp_left every_bit
  calc (unif (Fin K → Z.forms W)).pr (value · = 0)
    _ = (unif (Fin K → F₂)).pr (· = 0) := pr_unif_comp (law_of_surjective value onto) (· = 0)
    _ = 1 / 2 ^ K := by simp [pr_unif_eq]

/-- Where one label is nonzero, the labels take all `q` values, since they form a vector space over `F`. -/
theorem exists_label_eq (nonzero : Z.label z g ≠ 0) (y : F) : ∃ z', Z.label z' g = y := by
  obtain ⟨z', multiple⟩ := Z.range_eq.ge ((Λ.eigenspace ν Z.χ).smul_mem (y / Z.label z g) (Z.range_eq.le ⟨z, rfl⟩))
  exact ⟨z', by simp [multiple, nonzero]⟩

/-- So the window shows at least `e` independent bits. -/
theorem bits_le_finrank_forms (hg : g ∈ W) (nonzero : Z.label z g ≠ 0) : bits F ≤ Module.finrank F₂ (Z.forms W) := by
  rw [← Alphabet.finrank_eq]
  refine LinearMap.finrank_le_finrank_of_injective (f := (Z.bit g).codRestrict _ (Z.bit_mem_forms hg)) ?_
  intro c c' same
  replace same : Z.bit g c = Z.bit g c' := congrArg Subtype.val same
  refine FiniteField.eq_of_forall_trace_mul_eq F₂ fun y => ?_
  obtain ⟨z', rfl⟩ := Z.exists_label_eq nonzero y
  rw [← bit_dotProduct, ← bit_dotProduct, same]

/-- Hence `K` random forms are usually independent, which makes the hash surjective. -/
theorem pr_hash_not_surjective_le (hg : g ∈ W) (nonzero : Z.label z g ≠ 0) :
    ((unif (Fin K → Z.forms W)).pr fun ψ => ¬Function.Surjective (hash ψ)) ≤ 2 ^ K / 2 ^ bits F := by
  have onto (ψ : Fin K → Z.forms W) (independent : LinearIndependent F₂ ψ) : Function.Surjective (hash ψ) :=
    rank_eq_card_height_iff_surjective.1
      (LinearIndependent.rank_matrix (independent.map' (Z.forms W).subtype (Submodule.ker_subtype _)))
  refine (Law.pr_mono _ fun ψ => mt (onto ψ)).trans ((pr_not_linearIndependent_le (K := F₂)).trans ?_)
  rw [ZMod.card, Fintype.card_fin, Nat.cast_ofNat]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ one_le_two (Z.bits_le_finrank_forms hg nonzero))

end

/-! ## In a random window -/

variable [NeZero ν]

/-- A nonzero label vanishes at `g` with probability at most `4 δ`. So an event that is rare in the windows at the other
`g` is rare overall. -/
theorem pr_windowHash_le {E : Hash K n → Prop} {ε : ℝ} (hε : 0 ≤ ε) {z : Position n} (nonzero : z ≠ 0)
    (rare : ∀ t g, Z.label z g ≠ 0 → ((unif (Fin K → Z.forms (window t g))).pr fun ψ => E (.of fun i => ψ i)) ≤ ε) :
    (law (Z.windowHash K)).pr E ≤ ε + 4 * δ := by
  have zeros : ((unif (G F ν)).pr fun g => Z.label z g = 0) ≤ 4 * δ :=
    Λ.few_agreements (Z.label_mem z) (zero_mem _) ((map_ne_zero_iff _ Z.injective).2 nonzero)
  rw [pr_windowHash]
  refine Law.ex_le_const _ fun t => ?_
  exact (Law.ex_le_add_pr _ hε (fun _ => Law.pr_le_one ..) (rare t)).trans (add_le_add le_rfl zeros)

/-- **Two positions rarely collide,** because the label of their difference is nonzero in most windows. -/
theorem pr_collision_le {z z' : Position n} (ne : z ≠ z') :
    ((law (Z.windowHash K)).pr fun φ => φ *ᵥ z = φ *ᵥ z') ≤ 1 / 2 ^ K + 4 * δ := by
  have difference (φ : Hash K n) : φ *ᵥ z = φ *ᵥ z' ↔ φ *ᵥ (z - z') = 0 := by rw [mulVec_sub, sub_eq_zero]
  simp only [difference]
  exact Z.pr_windowHash_le (by positivity) (sub_ne_zero.2 ne) fun t g nonzero =>
    (Z.pr_hash_eq_zero (mem_window_self t g) nonzero).le

/-- **The hash is usually surjective.** -/
theorem pr_not_surjective_le :
    ((law (Z.windowHash K)).pr fun φ => ¬Function.Surjective (φ *ᵥ ·)) ≤ 2 ^ K / 2 ^ bits F + 4 * δ := by
  have ones : (1 : Position n) ≠ 0 := Function.ne_iff.2 ⟨⟨0, Z.pos⟩, one_ne_zero⟩
  exact Z.pr_windowHash_le (by positivity) ones fun t g => Z.pr_hash_not_surjective_le (mem_window_self t g)

end Labels

end TestableCodes
