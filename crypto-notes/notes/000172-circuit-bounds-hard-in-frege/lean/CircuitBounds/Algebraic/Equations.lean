import CircuitBounds.Algebraic.Characters
/-!
# A functional that believes the equations ⟨a_α, x⟩ = f(α)

The inner product `⟨a α, x⟩` is computed in stages, one for each coordinate. A monomial sees a small set `Z` of stages,
and so a small space of linear forms in `x`. Suppose that the vectors of a few further inputs are independent of each
other and of that space. Then short derivations from the equations never conflict. The pseudo-expectation of the paper
*believes* what they derive: it treats the derived forms as constants, and all other forms as uniformly random.
-/
noncomputable section
namespace CircuitBounds.Algebraic
variable {A F K : Type} [Field F] [Field K] {N : ℕ}

/-! ## Stages and their linear forms -/

/-- The first `t` coordinates of a vector, followed by zeros. -/
def truncate (t : ℕ) (v : Fin N → F) : Fin N → F := fun k => if k.val < t then v k else 0

/-- The forms of the stage `j` on the input `α`: the entry `x j`, the partial sum before it, and the whole inner product. -/
def stageForm (a : A → Fin N → F) (stage : A × Fin N) : Fin 3 → Fin N → F
  | 0 => Pi.single stage.2 1
  | 1 => truncate stage.2 (a stage.1)
  | 2 => a stage.1

/-- The space L(Z) of the paper. -/
def formsOf (a : A → Fin N → F) (Z : Finset (A × Fin N)) : Submodule F (Fin N → F) :=
  Submodule.span F (Set.range fun z : Z × Fin 3 => stageForm a z.1 z.2)

variable {a : A → Fin N → F} {Z Z' : Finset (A × Fin N)}

theorem stageForm_mem {stage} (mem : stage ∈ Z) (i : Fin 3) : stageForm a stage i ∈ formsOf a Z :=
  Submodule.subset_span ⟨(⟨stage, mem⟩, i), rfl⟩

theorem formsOf_mono (sub : Z ⊆ Z') : formsOf a Z ≤ formsOf a Z' :=
  Submodule.span_le.2 (Set.range_subset_iff.2 fun z => stageForm_mem (sub z.1.2) z.2)

variable [DecidableEq A]

/-- The set I(Z) of the paper. -/
def inputsOf (Z : Finset (A × Fin N)) : Finset A := Z.image Prod.fst

theorem vector_mem_formsOf {α : A} (input : α ∈ inputsOf Z) : a α ∈ formsOf a Z := by
  obtain ⟨stage, mem, rfl⟩ := Finset.mem_image.1 input
  exact stageForm_mem mem 2

/-- The coefficients vanish outside the inputs of `Z`. -/
def SupportedOn (c : A → F) (Z : Finset (A × Fin N)) : Prop := ∀ α ∉ inputsOf Z, c α = 0

theorem SupportedOn.add {c c' : A → F} (h : SupportedOn c Z) (h' : SupportedOn c' Z') : SupportedOn (c + c') (Z ∪ Z') :=
  fun α outside => by
    rw [inputsOf, Finset.image_union, Finset.mem_union, not_or] at outside
    rw [Pi.add_apply, h α outside.1, h' α outside.2, add_zero]

variable [Fintype A]

/-- **Condition (13.2).** The vectors of the inputs of `Z'` that are new to `Z` are independent modulo the forms of `Z`. -/
def Independent (a : A → Fin N → F) (Z Z' : Finset (A × Fin N)) : Prop :=
  ∀ c : A → F, SupportedOn c Z' → ∑ α, c α • a α ∈ formsOf a Z → SupportedOn c Z

/-- The vectors are independent enough for the family `𝒴` of sets of stages. -/
def GoodFor (a : A → Fin N → F) (𝒴 : Finset (Finset (A × Fin N))) : Prop :=
  ∀ Z ∈ 𝒴, ∀ Z₁ ∈ 𝒴, ∀ Z₂ ∈ 𝒴, Independent a Z (Z₁ ∪ Z₂)

/-! ## Short derivations -/

/-- The equation `⟨u, x⟩ = t` is a combination of the equations `⟨a α, x⟩ = b α` for the inputs of one set in `𝒴`. -/
def Derives (a : A → Fin N → F) (b : A → F) (𝒴 : Finset (Finset (A × Fin N))) (u : Fin N → F) (t : F) : Prop :=
  ∃ Z ∈ 𝒴, ∃ c : A → F, SupportedOn c Z ∧ ∑ α, c α • a α = u ∧ ∑ α, c α * b α = t

namespace Derives
variable {b : A → F} {𝒴 : Finset (Finset (A × Fin N))} {u v : Fin N → F} {t t' : F}

theorem zero (empty : ∅ ∈ 𝒴) : Derives a b 𝒴 0 0 := ⟨∅, empty, 0, fun _ _ => rfl, by simp, by simp⟩

theorem multiple (mem : Z ∈ 𝒴) {α : A} (input : α ∈ inputsOf Z) (c : F) : Derives a b 𝒴 (c • a α) (c * b α) :=
  ⟨Z, mem, fun β => if β = α then c else 0, fun β outside => ite_eq_right fun e : β = α => outside (e ▸ input), by simp, by simp⟩

theorem neg : Derives a b 𝒴 u t → Derives a b 𝒴 (-u) (-t) := by
  rintro ⟨Z, mem, c, supported, rfl, rfl⟩
  exact ⟨Z, mem, -c, fun α outside => by simp [supported α outside], by simp, by simp⟩

/-- If the sum of two derived equations is a form of `Z`, then only the equations of `Z` are left in it. -/
theorem add (good : GoodFor a 𝒴) (mem : Z ∈ 𝒴) (small : u + v ∈ formsOf a Z) :
    Derives a b 𝒴 u t → Derives a b 𝒴 v t' → Derives a b {Z} (u + v) (t + t') := by
  rintro ⟨Z₁, mem₁, c₁, supported₁, rfl, rfl⟩ ⟨Z₂, mem₂, c₂, supported₂, rfl, rfl⟩
  have sum : ∑ α, (c₁ + c₂) α • a α = ∑ α, c₁ α • a α + ∑ α, c₂ α • a α := by simp [add_smul, Finset.sum_add_distrib]
  exact ⟨Z, by simp, c₁ + c₂, good Z mem Z₁ mem₁ Z₂ mem₂ _ (supported₁.add supported₂) (sum ▸ small), sum,
    by simp [add_mul, Finset.sum_add_distrib]⟩

theorem of_singleton (mem : Z ∈ 𝒴) : Derives a b {Z} u t → Derives a b 𝒴 u t :=
  fun ⟨_, e, h⟩ => ⟨_, Finset.mem_singleton.1 e ▸ mem, h⟩

theorem unique (good : GoodFor a 𝒴) (empty : ∅ ∈ 𝒴) (h : Derives a b 𝒴 u t) (h' : Derives a b 𝒴 u t') : t = t' := by
  obtain ⟨Z, e, c, supported, -, total⟩ := add good empty (by simp) h h'.neg
  rw [Finset.mem_singleton.1 e] at supported
  exact add_neg_eq_zero.1 (total.symm.trans (Finset.sum_eq_zero fun α _ => by simp [supported α (by simp [inputsOf])]))

end Derives

/-- **Lemma 13.4.** The functional gives the character of `u` the value `ψ t` if `⟨u, x⟩ = t` has a short derivation, and
otherwise the value 0. -/
theorem exists_believer [Fintype F] {ψ : AddChar F K} (separates : Separates ψ) {𝒴 : Finset (Finset (A × Fin N))}
    (good : GoodFor a 𝒴) (empty : ∅ ∈ 𝒴) (b : A → F) :
    ∃ E : ((Fin N → F) → K) →ₗ[K] K, E 1 = 1 ∧ (∀ Z ∈ 𝒴, ∀ α ∈ inputsOf Z, ∀ c, E (χ ψ (c • a α)) = ψ (c * b α)) ∧
      ∀ u v, (∃ Z ∈ 𝒴, u ∈ formsOf a Z) → (∃ Z ∈ 𝒴, u + v ∈ formsOf a Z) → E (χ ψ v) ≠ 0 →
        E (χ ψ (u + v)) = E (χ ψ u) * E (χ ψ v) := by
  classical
  obtain ⟨E, values⟩ := separates.exists_functional fun u => if h : ∃ t, Derives a b 𝒴 u t then ψ h.choose else 0
  have derived {u t} (h : Derives a b 𝒴 u t) : E (χ ψ u) = ψ t := by
    have some : ∃ t, Derives a b 𝒴 u t := ⟨t, h⟩
    rw [values, dite_eq_left some, some.choose_spec.unique good empty h]
  have underived {u} (h : ¬∃ t, Derives a b 𝒴 u t) : E (χ ψ u) = 0 := by rw [values, dite_eq_right h]
  refine ⟨E, by simpa using derived (.zero empty), fun Z mem α input c => derived (.multiple mem input c), ?_⟩
  rintro u v ⟨Z, mem, small⟩ ⟨Z', mem', small'⟩ nonzero
  obtain ⟨t', hv⟩ := not_not.1 (mt underived nonzero)
  by_cases hu : ∃ t, Derives a b 𝒴 u t
  · obtain ⟨t, hu⟩ := hu
    rw [derived hu, derived hv, derived ((hu.add good mem' small' hv).of_singleton mem'), AddChar.map_add_eq_mul]
  · rw [underived hu, zero_mul]
    refine underived fun ⟨t, h⟩ => hu ⟨t + -t', ?_⟩
    simpa using (h.add good mem (by simpa using small) hv.neg).of_singleton mem

end CircuitBounds.Algebraic
