import Shared.Algebra.Fields.Trace
import TestableCodes.Construction.Labels
import TestableCodes.Construction.ReedMuller
import TestableCodes.Construction.Windows

/-!
# The construction (Section 4)

Every position has a label, which is a word of a second code of constant rate (`Construction/Labels.lean`). We cover the
coordinates of a label with `O (n)` windows of constant size (`Construction/Windows.lean`). Of the Reed–Muller checks of
degree `K`, we keep only those that depend on a single window. Each window has a constant number of checks, so the
redundancy is `O (n)`, which is logarithmic in the length `2 ^ n`.
-/

noncomputable section

namespace TestableCodes.Labels
open Finset

variable {F : Type} [Field F] [Fintype F] [Alphabet F] {r ν n : ℕ} {δ : ℝ} {Λ : LocalCodes F r δ} (Z : Labels Λ ν n)
  {W W' : Set (G F ν)}

/-! ## What a window shows -/

/-- The bits of a symbol `y` are the traces `Tr (c y)`. This is one bit of the symbol at `g`, as a linear form in the
position. -/
def bit (g : G F ν) : F →ₗ[F₂] Fin n → F₂ :=
  .pi fun j => Algebra.trace F₂ F ∘ₗ LinearMap.mulRight F₂ (Z.label (Pi.single j 1) g)

theorem bit_dotProduct (g : G F ν) (c : F) (z : Position n) :
    Z.bit g c ⬝ᵥ z = Algebra.trace F₂ F (c * Z.label z g) := by
  conv_rhs => rw [pi_eq_sum_univ' z]
  simp [bit, dotProduct, mul_sum, mul_comm (z _)]

/-- The linear forms that depend only on the symbols in `W`. -/
def forms (W : Set (G F ν)) : Submodule F₂ (Fin n → F₂) := .span F₂ {a | ∃ g ∈ W, ∃ c, Z.bit g c = a}

theorem bit_mem_forms {g : G F ν} (hg : g ∈ W) (c : F) : Z.bit g c ∈ Z.forms W := Submodule.subset_span ⟨g, hg, c, rfl⟩

/-- These forms show exactly the fragment of the label on `W`. -/
theorem eqOn_iff_forms_eq {z z' : Position n} :
    W.EqOn (Z.label z) (Z.label z') ↔ ∀ a ∈ Z.forms W, a ⬝ᵥ z = a ⬝ᵥ z' := by
  refine ⟨fun same a ha => ?_, fun same g hg => FiniteField.eq_of_forall_trace_mul_eq F₂ fun c => ?_⟩
  · rw [← sub_eq_zero, ← dotProduct_sub]
    refine LinearCode.mem_dual_span.2 ?_ a ha
    rintro _ ⟨g, hg, c, rfl⟩
    rw [dotProduct_sub, bit_dotProduct, bit_dotProduct, same hg, sub_self]
  · simpa only [bit_dotProduct, mul_comm c] using same _ (Z.bit_mem_forms hg c)

/-- The symbols at `g` and at `τ • g` differ by a fixed factor, so they show the same. -/
theorem forms_le (h : ∀ g' ∈ W', ∃ (τ : Torus F), ∃ g ∈ W, τ • g = g') : Z.forms W' ≤ Z.forms W := by
  refine Submodule.span_mono ?_
  rintro _ ⟨g', hg', c, rfl⟩
  obtain ⟨τ, g, hg, rfl⟩ := h g' hg'
  exact ⟨g, hg, c * Z.χ τ, funext fun j => by simp [bit, Z.label_smul, mul_assoc]⟩

/-- The sum of one bit `c x` of each symbol in a window. -/
def windowForm (t : WindowType) (g : G F ν) : ((Fin 3 → F) → F) →ₗ[F₂] Fin n → F₂ :=
  ∑ x, Z.bit (t.point g x) ∘ₗ LinearMap.proj x

theorem windowForm_apply (t : WindowType) (g : G F ν) (c : (Fin 3 → F) → F) :
    Z.windowForm t g c = ∑ x, Z.bit (t.point g x) (c x) := LinearMap.sum_apply ..

/-- Every form that a window shows is such a sum. -/
theorem range_windowForm (t : WindowType) (g : G F ν) : LinearMap.range (Z.windowForm t g) = Z.forms (window t g) := by
  classical
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨c, rfl⟩
    rw [windowForm_apply]
    exact Submodule.sum_mem _ fun x _ => Z.bit_mem_forms (W := window t g) ⟨x, rfl⟩ _
  · rintro _ ⟨_, ⟨x, rfl⟩, c, rfl⟩
    exact ⟨Pi.single x c, by simp [windowForm_apply, Pi.single_apply, apply_ite (Z.bit _)]⟩

/-! ## The checks -/

/-- The space `V_W` of the checks of degree at most `K` that depend only on the symbols in `W`. -/
abbrev localChecks (K : ℕ) (W : Set (G F ν)) : LinearCode F₂ (Position n) := reedMuller (Z.forms W) K

/-- **The space `V` of all parity checks** (Definition 4.3). The testable code is its dual. -/
def checks (K : ℕ) : LinearCode F₂ (Position n) := ⨆ W : WindowType × G F ν, Z.localChecks K (window W.1 W.2)

variable {K : ℕ}

theorem localChecks_le (t : WindowType) (g : G F ν) : Z.localChecks K (window t g) ≤ Z.checks K :=
  le_iSup (fun W : WindowType × G F ν => Z.localChecks K (window W.1 W.2)) (t, g)

/-- Errors that explain a word in every window explain it. -/
theorem explains_checks {x w : Word n} (h : ∀ t g, Explains (Z.localChecks K (window t g)) x w) :
    Explains (Z.checks K) x w := fun _ hp =>
  Submodule.iSup_induction _ hp (motive := fun p => p ⬝ᵥ x = p ⬝ᵥ w) (fun W => h W.1 W.2) (by simp)
    fun p p' hp hp' => by rw [add_dotProduct, add_dotProduct, hp, hp']

theorem translationInvariant_checks : TranslationInvariant (Z.checks K) := fun s _ hp =>
  Submodule.iSup_induction _ hp (motive := fun p => translate s p ∈ Z.checks K)
    (fun W p hp => Z.localChecks_le W.1 W.2 (translationInvariant_reedMuller s p hp)) (zero_mem _) fun _ _ => add_mem

/-- **The redundancy is logarithmic** (equation 4.4). -/
theorem dim_checks_le : (Z.checks K).dim ≤ 15 * Fintype.card F ^ 27 * (bits F * Fintype.card F ^ 3 + 1) ^ K * n := by
  have one_window (t g) : (Z.localChecks K (window t g)).dim ≤ (bits F * Fintype.card F ^ 3 + 1) ^ K := by
    refine dim_reedMuller_le.trans (Nat.pow_le_pow_left (Nat.succ_le_succ ?_) K)
    rw [← range_windowForm]
    exact (LinearMap.finrank_range_le _).trans (by simp [Module.finrank_pi_fintype, Alphabet.finrank_eq, mul_comm])
  calc (Z.checks K).dim ≤ ∑ _W : WindowType × G F ν, (bits F * Fintype.card F ^ 3 + 1) ^ K :=
      (Submodule.finrank_iSup_le _).trans (sum_le_sum fun W _ => one_window W.1 W.2)
    _ = 15 * Fintype.card (G F ν) * (bits F * Fintype.card F ^ 3 + 1) ^ K := by simp [WindowType.card_eq]
    _ ≤ 15 * (Fintype.card F ^ 27 * n) * (bits F * Fintype.card F ^ 3 + 1) ^ K :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ Z.rate)
    _ = _ := by ac_rfl

end TestableCodes.Labels
