import TestableCodes.Construction.TwoSided

/-!
# The two-sided code has constant rate (Lemma 4.1)

Two codes of such low rate as `𝒜` and its mirror image have no obvious reason to intersect. But their intersection `ℬ`
is the space of `G`-invariants of `𝒜 ⊗ 𝒜`, and a `2`-group has many invariants in characteristic `2`.

The subgroup `P` of Lemma 3.9 has `|P|` independent invariants. The paper passes from `P` to `G` along a chain of
subgroups of index `2`. We do it in one step, by showing that a `P`-invariant is determined by one word of `ℬ` for each
coset of `P`.
-/

noncomputable section

namespace TestableCodes
open Finset

variable {F : Type} [Field F] [Fintype F] [Alphabet F] {r ν : ℕ} {δ : ℝ}

/-- A `2`-group that acts on a nonzero space of functions in characteristic `2` fixes a nonzero function. Otherwise `0`
would be the only fixed point, and the number of functions would be odd. -/
theorem eq_bot_of_no_invariants {Γ X : Type} [Group Γ] [Finite Γ] [MulAction Γ X] [Finite X] (hΓ : IsPGroup 2 Γ)
    {N : Submodule F (X → F)} (stable : ∀ T ∈ N, ∀ h : Γ, (fun x => T (h • x)) ∈ N)
    (none : ∀ T ∈ N, (∀ (h : Γ) x, T (h • x) = T x) → T = 0) : N = ⊥ := by
  let _ : MulAction Γ N :=
    { smul h T := ⟨fun x => T.1 (h⁻¹ • x), stable T.1 T.2 h⁻¹⟩
      one_smul T := Subtype.ext (funext fun x => congrArg T.1 (by simp))
      mul_smul h h' T := Subtype.ext (funext fun x => congrArg T.1 (by simp [mul_smul])) }
  by_contra nonzero
  have even : 2 ∣ Nat.card N := by
    rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card, Alphabet.card_eq]
    exact dvd_pow (dvd_pow_self 2 (NeZero.ne _)) (mt Submodule.finrank_eq_zero.1 nonzero)
  obtain ⟨T, fixed, ne⟩ := hΓ.exists_fixed_point_of_prime_dvd_card_of_fixed_point N even (a := 0) fun _ => rfl
  refine ne (Subtype.ext (none T T.2 fun h x => ?_).symm)
  have invariant : T.1 (h⁻¹⁻¹ • x) = T.1 x := congrFun (congrArg Subtype.val (fixed h⁻¹)) x
  rwa [inv_inv] at invariant

namespace LocalCodes
variable (Λ : LocalCodes F r δ) {T : G F ν × G F ν → F}

variable (ν) in
/-- `𝒜 ⊗ 𝒜` consists of the arrays whose rows and columns lie in `𝒜`. -/
def tensorSquare : Submodule F (G F ν × G F ν → F) :=
  ⨅ k, ⨅ g, (Λ.left ν k).comap (LinearMap.funLeft F F (g, ·)) ⊓ (Λ.left ν k).comap (LinearMap.funLeft F F (·, g))

theorem mem_tensorSquare :
    T ∈ Λ.tensorSquare ν ↔ ∀ k g, (fun g' => T (g, g')) ∈ Λ.left ν k ∧ (fun g' => T (g', g)) ∈ Λ.left ν k := by
  simp only [tensorSquare, Submodule.mem_iInf]
  rfl

/-- `G` acts by left translation in both factors. -/
theorem translate_mem_tensorSquare (hT : T ∈ Λ.tensorSquare ν) (h : G F ν) :
    (fun x => T (h • x)) ∈ Λ.tensorSquare ν :=
  Λ.mem_tensorSquare.2 fun k g =>
    (Λ.mem_tensorSquare.1 hT k (h * g)).imp (Λ.translate_mem_left · h) (Λ.translate_mem_left · h)

/-- An invariant has the form `(g, g') ↦ f (g⁻¹ g')`. One of its rows is `f`, and one of its columns is the mirror image
of `f`. So `f` lies in `ℬ`. -/
theorem exists_of_invariant (hT : T ∈ Λ.tensorSquare ν) (invariant : ∀ (h : G F ν) x, T (h • x) = T x) :
    ∃ f ∈ Λ.twoSided ν, ∀ g g', T (g, g') = f (g⁻¹ * g') := by
  have shape (g g') : T (g, g') = T (1, g⁻¹ * g') := by simpa using (invariant g⁻¹ (g, g')).symm
  have mirror : (fun g => T (1, g⁻¹)) = fun g => T (g, 1) := funext fun g => by rw [shape g 1, mul_one]
  refine ⟨fun g => T (1, g), Λ.mem_twoSided.2 fun k => ?_, shape⟩
  rw [mem_right, mirror]
  exact Λ.mem_tensorSquare.1 hT k 1

/-- Let `proj` be a linear projection onto `ℬ`, and apply it to the first row of every translate of an array. The
results determine the array, because the arrays for which they all vanish form a `G`-stable space with no nonzero
invariant. -/
theorem eq_zero_of_rows {proj : (G F ν → F) →ₗ[F] Λ.twoSided ν} (fixes : ∀ f : Λ.twoSided ν, proj f = f)
    (hT : T ∈ Λ.tensorSquare ν) (rows : ∀ h, (proj fun g => T (h, h * g)) = 0) : T = 0 := by
  let N := Λ.tensorSquare ν ⊓ ⨅ h, LinearMap.ker (proj ∘ₗ LinearMap.funLeft F F fun g => (h, h * g))
  have mem (T) : T ∈ N ↔ T ∈ Λ.tensorSquare ν ∧ ∀ h, (proj fun g => T (h, h * g)) = 0 :=
    and_congr_right' (Submodule.mem_iInf _)
  have stable (T) (hT : T ∈ N) (h : G F ν) : (fun x => T (h • x)) ∈ N := by
    rw [mem] at hT ⊢
    exact ⟨Λ.translate_mem_tensorSquare hT.1 h, fun h' => by simpa [mul_assoc] using hT.2 (h * h')⟩
  have none (T) (hT : T ∈ N) (invariant : ∀ (h : G F ν) x, T (h • x) = T x) : T = 0 := by
    rw [mem] at hT
    obtain ⟨f, hf, shape⟩ := Λ.exists_of_invariant hT.1 invariant
    have vanishes : proj f = 0 := by simpa [shape] using hT.2 1
    obtain rfl : f = 0 := congrArg Subtype.val ((fixes ⟨f, hf⟩).symm.trans vanishes)
    exact funext fun x => shape x.1 x.2
  exact (Submodule.eq_bot_iff N).1 (eq_bot_of_no_invariants G.isPGroup stable none) T ((mem T).2 ⟨hT, rows⟩)

/-- A word of `𝒜` with independent translates by `P` gives `|P|` independent `P`-invariants of `𝒜 ⊗ 𝒜`. They are the
sums over `P` of the translates of `f ⊗ f'`, where `f'` is a linear combination of translates of the word `f`. -/
theorem exists_invariants {P : Subgroup (G F ν)} [Fintype P] {f : G F ν → F} (hf : ∀ k, f ∈ Λ.left ν k)
    (independent : LinearIndependent F fun (p : P) g => f (p * g)) :
    ∃ T : (P → F) →ₗ[F] G F ν × G F ν → F, Function.Injective T ∧
      ∀ a, T a ∈ Λ.tensorSquare ν ∧ ∀ (h : P) g g', T a (h * g, h * g') = T a (g, g') := by
  let translates := Fintype.linearCombination F fun (p : P) g => f (p * g)
  have codeword (a k) : translates a ∈ Λ.left ν k :=
    Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Λ.translate_mem_left (hf k) p)
  let T : (P → F) →ₗ[F] G F ν × G F ν → F :=
    { toFun a x := ∑ p : P, translates a (p * x.2) * f (p * x.1)
      map_add' a b := by ext x; simp [add_mul, sum_add_distrib]
      map_smul' c a := by ext x; simp [mul_sum, mul_assoc] }
  have row (a g) : (fun g' => T a (g, g')) = ∑ p : P, f (p * g) • fun g' => translates a (p * g') := by
    ext g'; simp [T, mul_comm]
  have column (a g') : (fun g => T a (g, g')) = translates fun p => translates a (p * g') := by
    ext g; simp [T, translates, Fintype.linearCombination_apply]
  have injective {a} (zero : translates a = 0) : a = 0 := funext (Fintype.linearIndependent_iff.1 independent a zero)
  refine ⟨T, (injective_iff_map_eq_zero T).2 fun a zero => ?_, fun a => ⟨?_, fun h g g' => ?_⟩⟩
  · -- We use the independence of the translates twice, once in each factor.
    have coefficients (g') : (fun p : P => translates a (p * g')) = 0 := injective (by rw [← column, zero]; rfl)
    exact injective (funext fun g' => by simpa using congrFun (coefficients g') 1)
  · refine Λ.mem_tensorSquare.2 fun k g => ?_
    rw [row, column]
    exact ⟨Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Λ.translate_mem_left (codeword a k) p), codeword _ k⟩
  · exact Fintype.sum_equiv (Equiv.mulRight h) _ _ fun p => by simp [mul_assoc]

/-- **Lemma 4.1.** The code `ℬ` has dimension at least `|G| / q ^ 24`. -/
theorem card_le_dim_twoSided (ν : ℕ) : Fintype.card (G F ν) ≤ Fintype.card F ^ 24 * (Λ.twoSided ν).dim := by
  obtain ⟨P, f, index, codeword, independent⟩ := Λ.exists_independent_translates ν
  have := Fintype.ofFinite P
  have := Fintype.ofFinite (G F ν ⧸ P)
  obtain ⟨T, injective, hT⟩ := Λ.exists_invariants codeword independent
  obtain ⟨proj, fixes⟩ := (Λ.twoSided ν).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  -- A `P`-invariant has only one translate for each coset of `P`.
  let rows : (P → F) →ₗ[F] G F ν ⧸ P → Λ.twoSided ν :=
    .pi fun c => proj ∘ₗ (LinearMap.funLeft F F fun g => (c.out⁻¹, c.out⁻¹ * g)) ∘ₗ T
  have row_eq (a h) : (proj fun g => T a (h, h * g)) = rows a (QuotientGroup.mk h⁻¹) := by
    obtain ⟨p, hp⟩ := QuotientGroup.mk_out_eq_mul P h⁻¹
    exact congrArg proj (funext fun g => by simpa [hp, mul_assoc] using ((hT a).2 p⁻¹ h (h * g)).symm)
  have determined : Function.Injective rows := by
    rw [injective_iff_map_eq_zero] at injective ⊢
    refine fun a zero => injective a (Λ.eq_zero_of_rows (LinearMap.congr_fun fixes) (hT a).1 fun h => ?_)
    rw [row_eq, zero, Pi.zero_apply]
  have many : Nat.card P ≤ P.index * (Λ.twoSided ν).dim := by
    simpa [Module.finrank_pi_fintype, Subgroup.index_eq_card] using LinearMap.finrank_le_finrank_of_injective determined
  calc Fintype.card (G F ν) = P.index * Nat.card P := by rw [P.index_mul_card, Nat.card_eq_fintype_card]
    _ ≤ Fintype.card F ^ 12 * (Fintype.card F ^ 12 * (Λ.twoSided ν).dim) :=
      Nat.mul_le_mul index (many.trans (Nat.mul_le_mul_right _ index))
    _ = Fintype.card F ^ 24 * (Λ.twoSided ν).dim := by ring

end LocalCodes

end TestableCodes
