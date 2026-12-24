import BeyondAlekhnovich.Conventions.Assumption
import BeyondAlekhnovich.Conventions.Families
import BeyondAlekhnovich.SecretList.List
import BeyondAlekhnovich.SecretList.Plant

/-!
# The matrix pads (Proposition 16.1)

Take `k + 1` random combinations of the secret list, and replace their coefficients by an LPN instance with a secret `ψ`
of `k` bits. The families still look uniform, but the last is now the combination `ψ` of the others, plus thin noise.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Cryptography Filter Shared
set_option synthInstance.maxSize 2000

/-- Families of `n ^ d` square matrices of side `n ^ m`. -/
abbrev Squares (n d m : ℕ) : Type := Fam (Fin (n ^ d)) (Fin (n ^ m)) (Fin (n ^ m))

/-- There is a **matrix pad** of length `K`: a pseudorandom pair `(G, G(ψ) + E)`, where `G` is a list of `K` families
and the noise `E` has width `1 / n ^ θ`. The list, the secret and the noise may all depend on one another. -/
def HasMatrixPad (K : ℕ → ℕ) (d m θ : ℕ) : Prop :=
  ∃ pad : ∀ n, Law ((Fin (K n) → Squares n d m) × Squares n d m), LooksUniform pad ∧
    ∀ᶠ n in atTop, ∀ x ∈ (pad n).support, ∃ ψ E, Thin (1 / (n : ℝ) ^ θ) E ∧ x.2 = combine x.1 ψ + E

section
variable {κ J R C : Type} [Fintype κ] [Fintype J] [Fintype R] [Fintype C]

/-- The form of Proposition 15.1, for a list of families `G` and one more family `Y`. -/
def ListedPair (ρ total ε : ℝ) (S : Submodule F2 ((κ → Fam J R C) × Fam J R C)) (F : (κ → Fam J R C) × Fam J R C) : Prop :=
  Thin ε (Function.uncurry fun i : Option κ => i.elim F.2 F.1) ∧
    ∃ 𝒜, ThinlySpanned ρ total 𝒜 ∧ ∀ x, x ∈ S ↔ (∀ i, x.1 i ∈ 𝒜) ∧ x.2 ∈ 𝒜

/-- Keep only as many of the families as are needed. -/
theorem exists_listedPair {I : Type} [Fintype I] (f : Option κ ↪ I) (ρ total ε : ℝ) :
    ∃ Λ : (I → Fam J R C) →ₗ[F2] (κ → Fam J R C) × Fam J R C, Function.Surjective Λ ∧
      ∀ S F, Listed ρ total ε S F → ListedPair ρ total ε (S.map Λ) (Λ F) := by
  let Λ : (I → Fam J R C) →ₗ[F2] (κ → Fam J R C) × Fam J R C :=
    F2.linearMap (.mk' (fun T => (fun i => T (f (some i)), T (f none))) fun _ _ => rfl)
  let lift (x : (κ → Fam J R C) × Fam J R C) (i : I) := (Function.invFun f i).elim x.2 x.1
  have inverse (x) : Λ (lift x) = x := by simp [Λ, lift, F2.linearMap_apply, Function.leftInverse_invFun f.injective _]
  refine ⟨Λ, fun x => ⟨_, inverse x⟩, ?_⟩
  rintro _ F ⟨thin, 𝒜, spanned, rfl⟩
  refine ⟨(thin.restrict (Prod.map f id) id id rfl rfl).congr (by rintro ⟨_ | _, _⟩ _ _ <;> rfl), 𝒜, spanned,
    fun x => ⟨?_, fun h => ⟨lift x, mem_tuplesIn.2 fun i => ?_, inverse x⟩⟩⟩
  · rintro ⟨T, hT, rfl⟩
    exact ⟨fun _ => mem_tuplesIn.1 hT _, mem_tuplesIn.1 hT _⟩
  · simp only [lift]
    cases Function.invFun f i
    exacts [h.2, h.1 _]

/-- Families in one border can be combined at no cost in width. -/
theorem Thin.combine_add {ε : ℝ} {G : κ → Fam J R C} {Y : Fam J R C}
    (h : Thin ε (Function.uncurry fun i : Option κ => i.elim Y G)) (ψ : κ → F2) : Thin ε (Y + combine G ψ) := by
  classical
  exact (h.combinations fun j k => if k.2 = j then k.1.elim 1 ψ else 0).congr fun j r c => by
    simp [Function.uncurry, Fintype.sum_prod_type, Fintype.sum_option, combine]

end

/-- The LPN instance takes the place of the uniform coefficients. -/
theorem plant {h d m g θ : ℕ} {I : Index h} {K : ℕ → ℕ} {η : ℕ → ℝ} (short : ∀ᶠ n in atTop, K n < n ^ h)
    (list : HasList I (.digits d) (.digits m) (.digits m) (fun n => 1 / (n : ℝ) ^ (θ + 2)) (fun n => (n : ℝ) ^ g)
      fun n => 1 / (n : ℝ) ^ (θ + 2))
    (lpn : Hides (fun n => unif (Fin (K n) → Fin (n ^ d) × Fin (n ^ m) × Fin (n ^ m) → F2)) fun n => bernoulliBits _ (η n))
    (rate : ∀ n, 0 ≤ η n ∧ η n ≤ 1 / (n ^ (g + (θ + 2)) : ℕ)) : HasMatrixPad K d m θ := by
  have := PolyCard.fin ((PolyBounded.id.pow h).of_eventually_le (short.mono fun _ => le_of_lt))
  suffices h : CanLookUniform fun n (_ : F2) (x : (Fin (K n) → Squares n d m) × Squares n d m) =>
      ∃ ψ E, Thin (1 / (n : ℝ) ^ θ) E ∧ x.2 = combine x.1 ψ + E by
    obtain ⟨μ, looks, form⟩ := h
    refine ⟨_, looks.drop_public, form.mono fun n form y hy => ?_⟩
    obtain ⟨x, hx, rfl⟩ := Law.mem_support_map.1 hy
    exact form x hx
  have pair : CosetCanLookUniform (V := fun n => (Fin (K n) → Squares n d m) × Squares n d m) fun n =>
      ListedPair (1 / (n : ℝ) ^ (θ + 2)) ((n : ℝ) ^ g) (1 / (n : ℝ) ^ (θ + 2)) :=
    CosetCanLookUniform.map list (short.mono fun n short =>
      exists_listedPair (Function.Embedding.nonempty_of_card_le (by simpa using short)).some ..)
  have fresh : LooksUniformGiven fun n => (Law.pure (0 : F2)).prod
      (noisy (unif (Fin (K n) → Fin (n ^ d) × Fin (n ^ m) × Fin (n ^ m) → F2)) (bernoulliBits _ (η n))) :=
    .of_indist ((Indistinguishable.refl _).prod (Indistinguishable.trans lpn (.of_eq fun n => Law.ext' fun φ => by
      simp only [noisy, Law.ex_prod, Law.ex_map, Law.ex_bind, Law.ex_const, ex_unif_pair])))
  refine pair.subst_of_negligible fresh .inv_two_pow ?_
  filter_upwards [eventually_ge_atTop 6, eventually_const_div_le 2 θ, eventually_const_div_le 1 (θ + 1)]
    with n hn twice once S F ⟨thin, 𝒜, spanned, mem⟩
  have one : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  obtain ⟨h0, h1⟩ := rate n
  push_cast at h1
  obtain ⟨Λ, rfl, rare⟩ := spanned.exists_planting (by positivity) h0
      (h1.trans ((div_le_one (by positivity)).2 (one_le_pow₀ one)))
    ((mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (by rw [pow_add]; field_simp)) hn
  refine ⟨(Λ.compLeft _).prodMap Λ, Submodule.ext fun x => (mem x).trans ⟨fun ⟨hG, y, hy⟩ => ?_, ?_⟩, ?_⟩
  · choose a ha using hG
    exact ⟨(a, y), Prod.ext (funext ha) hy⟩
  · rintro ⟨a, rfl⟩
    exact ⟨fun i => ⟨a.1 i, rfl⟩, a.2, rfl⟩
  simp only [noisy, Law.pr_prod, Law.ex_pure, Law.pr_bind, Law.pr_map]
  refine Law.ex_le_const _ fun a => Law.ex_le_const _ fun ψ => le_trans (Law.pr_mono _ fun e => mt fun errors => ?_) rare
  have width : (n : ℝ) * (1 / (n : ℝ) ^ (θ + 2)) = 1 / (n : ℝ) ^ (θ + 1) := by rw [pow_succ _ (θ + 1)]; field_simp
  rw [← mul_one_div] at twice
  refine ⟨ψ, _, (errors.add (thin.combine_add ψ)).mono (by rw [width]; linarith), ?_⟩
  have linear : combine (fun i => Λ (a i) + F.1 i) ψ = Λ (combine a ψ) + combine F.1 ψ := by
    simp [combine, Finset.sum_add_distrib]
  show Λ (combine a ψ + e) + F.2 = combine (fun i => Λ (a i) + F.1 i) ψ + _
  rw [linear, map_add]
  exact (add_add_cancel_right _ (combine F.1 ψ)).symm.trans (by abel)

/-- **Proposition 16.1.** There are matrix pads whose length depends on neither the number nor the size of the
matrices. -/
theorem matrix_pads (hard : Assumption) (θ : ℕ) : ∃ k : ℕ, ∀ d, ∀ᶠ m in atTop, HasMatrixPad (· ^ k) d m θ := by
  obtain ⟨g, lists⟩ := secret_list hard (θ + 2)
  obtain ⟨σ, -, lpn⟩ := hard.lpn
  obtain ⟨η, rate, lpn⟩ := lpn (· ^ (g + (θ + 2))) 1 (.of_forall fun n => by simpa using Nat.le_self_pow (by omega) n)
  refine ⟨(g + (θ + 2)) * σ, fun d => (lists d ((g + (θ + 2)) * σ + 1) d).mono fun m list => ?_⟩
  have renamed (K : ℕ → ℕ) (eq : K = fun n => (n ^ (g + (θ + 2))) ^ σ) :
      Hides (fun n => unif (Fin (K n) → Fin (n ^ d) × Fin (n ^ m) × Fin (n ^ m) → F2)) fun n => bernoulliBits _ (η n) := by
    subst eq
    exact lpn _
  exact plant ((eventually_gt_atTop 1).mono fun n hn => Nat.pow_lt_pow_right hn (Nat.lt_succ_self _))
    (list m (add_comm ..) (.digits _) _ _ _) (renamed _ (funext fun n => pow_mul ..)) rate

end BeyondAlekhnovich
