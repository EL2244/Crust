import TestableCodes.Light.Lists
import TestableCodes.Light.NoTwist

/-!
# Following the errors from window to window (Lemma 6.5)

We number the symbols at each coordinate of `O`, and read off the matchings as permutations. There is no twist, so the
numbering can be made consistent. Collecting the `j`th symbols then gives a function on `O` that follows one member of
each list.
-/

noncomputable section

namespace TestableCodes.LocalLists
open Function Equiv

variable {F : Type} [Field F] [Fintype F] [Alphabet F] {r ν n K D : ℕ} {δ : ℝ} {Λ : LocalCodes F r δ}
  {Z : Labels Λ ν n} {w : Word n} (L : LocalLists Z K D w)

/-- At each coordinate `g` of `O`, the symbols are `f 0 g, f 1 g, …`, without repetition. -/
structure Enumerates (f : Fin L.size → G F ν → F) : Prop where
  injective : ∀ {g}, g ∈ L.full → Injective (f · g)
  symbols_iff : ∀ {g y}, g ∈ L.full → (L.symbols g y ≠ 0 ↔ ∃ j, f j g = y)

/-- The symbol `y` at `a` **matches** the symbol `y'` at `b`. This means that, if `a` and `b` lie in `O` and in a common
window, then the member of its list that has the first symbol also has the second. -/
def Matches (a b : G F ν) (y y' : F) : Prop :=
  ∀ ⦃t g z⦄, a ∈ L.full ∩ window t g → b ∈ L.full ∩ window t g → L.list t g z ≠ 0 → Z.label z a = y → Z.label z b = y'

/-- A **sheet** picks a symbol at each coordinate of `O`, follows the matchings along every step, and has the symmetry
of a label. -/
structure IsSheet (f : G F ν → F) : Prop where
  symbols_ne_zero : ∀ {g}, g ∈ L.full → L.symbols g (f g) ≠ 0
  left : ∀ g i x, L.Matches g (u i x * g) (f g) (f (u i x * g))
  right : ∀ g i x, L.Matches g (g * u i x) (f g) (f (g * u i x))
  smul : ∀ (τ : Torus F) {g}, g ∈ L.full → f (τ • g) = Z.χ τ * f g

theorem exists_enumerates : ∃ f, L.Enumerates f := by
  have number (g) (hg : g ∈ L.full) : ∃ f : Fin L.size → F, Injective f ∧ ∀ y, L.symbols g y ≠ 0 ↔ ∃ j, f j = y := by
    have e : Fin L.size ≃ {y // L.symbols g y ≠ 0} :=
      (Fintype.equivFinOfCardEq ((Fintype.card_subtype _).trans hg)).symm
    refine ⟨fun j => e j, Subtype.val_injective.comp e.injective, fun y => ⟨fun hy => ⟨e.symm ⟨y, hy⟩, by simp⟩, ?_⟩⟩
    rintro ⟨j, rfl⟩
    exact (e j).2
  choose! f injective symbols using number
  exact ⟨fun j g => f g j, injective _, fun hg => symbols _ hg _⟩

private theorem χ_ne_zero (τ : Torus F) : Z.χ τ ≠ 0 := ((Group.isUnit τ).map Z.χ).ne_zero

/-! ## The matchings as permutations -/

namespace Enumerates
variable {L} {f : Fin L.size → G F ν → F} (E : L.Enumerates f) {t : WindowType} {g a b c : G F ν}
include E

theorem symbols_ne_zero (hg : g ∈ L.full) (j : Fin L.size) : L.symbols g (f j g) ≠ 0 := (E.symbols_iff hg).2 ⟨j, rfl⟩

theorem exists_member (ha : a ∈ L.full ∩ window t g) (j : Fin L.size) : ∃ z, L.list t g z ≠ 0 ∧ Z.label z a = f j a :=
  L.exists_member ha.2 (E.symbols_ne_zero ha.1 j)

theorem renumber (number : G F ν → Perm (Fin L.size)) : L.Enumerates fun j g => f (number g j) g where
  injective hg := (E.injective hg).comp (number _).injective
  symbols_iff hg := (E.symbols_iff hg).trans (number _).surjective.exists

/-- Any other way of listing the symbols at `g` differs by a permutation. -/
theorem exists_perm (hg : g ∈ L.full) {y : Fin L.size → F} (distinct : Injective y)
    (symbols : ∀ j, L.symbols g (y j) ≠ 0) : ∃ π : Perm (Fin L.size), ∀ j, f (π j) g = y j := by
  choose π hπ using fun j => (E.symbols_iff hg).1 (symbols j)
  have injective : Injective π := fun j j' same => distinct (by rw [← hπ, ← hπ, same])
  exact ⟨.ofBijective π (Finite.injective_iff_bijective.1 injective), hπ⟩

/-- One common window defines the matching from `a` to `b`, and all others agree with it. -/
theorem exists_matching (a b : G F ν) : ∃ π : Perm (Fin L.size), ∀ j, L.Matches a b (f j a) (f (π j) b) := by
  by_cases common : ∃ t g, a ∈ L.full ∩ window t g ∧ b ∈ L.full ∩ window t g
  · obtain ⟨t, g, ha, hb⟩ := common
    choose z member value using E.exists_member ha
    have distinct : Injective fun j => Z.label (z j) b := fun j j' same =>
      E.injective ha.1 (by simp only [← value, L.injOn_of_mem_full hb (member j) (member j') same])
    obtain ⟨π, hπ⟩ := E.exists_perm hb.1 distinct fun j => L.symbols_ne_zero hb (member j)
    refine ⟨π, fun j t' g' z' ha' hb' member' value' => ?_⟩
    rw [hπ, L.label_eq_of_label_eq 1 ha hb.2 (by simpa using ha'.2) (by simpa using hb'.2) (member j) member'
      (by rw [value, value'])]
  · exact ⟨1, fun _ t g _ ha hb => (common ⟨t, g, ha, hb⟩).elim⟩

theorem exists_symmetry (τ : Torus F) (g : G F ν) :
    ∃ σ : Perm (Fin L.size), g ∈ L.full → ∀ j, f (σ j) (τ • g) = Z.χ τ * f j g := by
  by_cases hg : g ∈ L.full
  · have scaling : Injective (Z.χ τ * ·) := mul_right_injective₀ (χ_ne_zero τ)
    have symbols (j : Fin L.size) : L.symbols (τ • g) (Z.χ τ * f j g) ≠ 0 := by
      rw [L.symbols_smul, push_ne_zero_iff scaling.injOn]
      exact ⟨_, E.symbols_ne_zero hg j, rfl⟩
    obtain ⟨σ, hσ⟩ := E.exists_perm (L.smul_mem_full τ hg) (scaling.comp (E.injective hg)) symbols
    exact ⟨σ, fun _ => hσ⟩
  · exact ⟨1, fun mem => (hg mem).elim⟩

/-- The matching `π_{a, b}`, as a permutation of the numbers. -/
def π (a b : G F ν) : Perm (Fin L.size) := (E.exists_matching a b).choose

/-- Multiplication by `χ (τ)`, from the symbols at `g` to those at `τ • g`, as a permutation of the numbers. -/
def sym (τ : Torus F) (g : G F ν) : Perm (Fin L.size) := (E.exists_symmetry τ g).choose

theorem matches_π (a b : G F ν) (j : Fin L.size) : L.Matches a b (f j a) (f (E.π a b j) b) :=
  (E.exists_matching a b).choose_spec j

theorem apply_sym (τ : Torus F) (hg : g ∈ L.full) (j : Fin L.size) : f (E.sym τ g j) (τ • g) = Z.χ τ * f j g :=
  (E.exists_symmetry τ g).choose_spec hg j

/-- Inside one window, every route follows the same member of the list. -/
theorem π_trans (ha : a ∈ L.full ∩ window t g) (hb : b ∈ L.full ∩ window t g) (hc : c ∈ L.full ∩ window t g) :
    E.π b c * E.π a b = E.π a c := by
  refine Equiv.ext fun j => E.injective hc.1 ?_
  obtain ⟨z, member, at_a⟩ := E.exists_member ha j
  have at_b := E.matches_π a b j ha hb member at_a
  exact (E.matches_π b c _ hb hc member at_b).symm.trans (E.matches_π a c j ha hc member at_a)

theorem sym_mul (τ τ' : Torus F) (hg : g ∈ L.full) : E.sym (τ * τ') g = E.sym τ (τ' • g) * E.sym τ' g := by
  refine Equiv.ext fun j => E.injective (L.smul_mem_full (τ * τ') hg) ((E.apply_sym _ hg j).trans ?_)
  simp only [mul_smul, Perm.mul_apply, E.apply_sym τ (L.smul_mem_full τ' hg), E.apply_sym τ' hg, map_mul, mul_assoc]

/-- A window and its conjugate match up their symbols in the same way. -/
theorem π_smul (τ : Torus F) (ha : a ∈ L.full ∩ window t g) (hb : b ∈ L.full ∩ window t g) :
    E.π (τ • a) (τ • b) * E.sym τ a = E.sym τ b * E.π a b := by
  have ha' : τ • a ∈ L.full ∩ window t (τ • g) := ⟨L.smul_mem_full τ ha.1, smul_mem_window ha.2 τ⟩
  have hb' : τ • b ∈ L.full ∩ window t (τ • g) := ⟨L.smul_mem_full τ hb.1, smul_mem_window hb.2 τ⟩
  refine Equiv.ext fun j => E.injective hb'.1 ?_
  obtain ⟨z, member, value⟩ := E.exists_member ha j
  obtain ⟨z', member', value'⟩ := E.exists_member ha' (E.sym τ a j)
  have at_a : Z.label z a = Z.label z' a := by
    rw [Z.label_smul, E.apply_sym τ ha.1, ← value] at value'
    exact (mul_left_cancel₀ (χ_ne_zero τ) value').symm
  have at_b : Z.label z b = Z.label z' b := L.label_eq_of_label_eq τ ha hb.2 ha'.2 hb'.2 member member' at_a
  calc _ = Z.label z' (τ • b) := (E.matches_π _ _ _ ha' hb' member' value').symm
    _ = Z.χ τ * f (E.π a b j) b := by rw [Z.label_smul, ← at_b, E.matches_π a b j ha hb member value]
    _ = _ := (E.apply_sym τ hb.1 _).symm

/-- The numbered lists form a system of matchings on `O`. -/
def matchings : Matchings L.full (Perm (Fin L.size)) where
  nonempty := L.nonempty_full
  saturated := L.saturated_full.mono L.δ_small
  smul_mem τ _ := L.smul_mem_full τ
  π := E.π
  sym := E.sym
  trans := E.π_trans
  sym_mul τ τ' _ := E.sym_mul τ τ'
  π_smul τ _ _ _ _ ha hb := eq_mul_inv_iff_mul_eq.2 (E.π_smul τ ha hb)

/-- In a consistent numbering, the `j`th symbols form a sheet. -/
theorem isSheet {number : G F ν → Perm (Fin L.size)} (consistent : E.matchings.IsConsistent number) (j : Fin L.size) :
    L.IsSheet fun g => f (number g j) g where
  symbols_ne_zero hg := E.symbols_ne_zero hg _
  left g i x _ _ _ ha hb := by
    rw [← consistent.left ha.1 hb.1]
    exact E.matches_π _ _ _ ha hb
  right g i x _ _ _ ha hb := by
    rw [← consistent.right ha.1 hb.1]
    exact E.matches_π _ _ _ ha hb
  smul τ g hg := by
    rw [← consistent.smul τ hg]
    exact E.apply_sym τ hg _

end Enumerates

/-- **Lemma 6.5.** The covering is trivial: `s` sheets account for all the symbols on `O`. -/
theorem exists_sheets [NeZero ν] (prime : (bits F).Prime) (large : D.factorial ≤ bits F) :
    ∃ f, L.Enumerates f ∧ ∀ j, L.IsSheet (f j) := by
  obtain ⟨f, E⟩ := L.exists_enumerates
  have few : Nat.card (Perm (Fin L.size)) ≤ bits F := by
    simpa [Fintype.card_perm] using (Nat.factorial_le L.size_le).trans large
  obtain ⟨number, consistent⟩ := E.matchings.exists_consistent_numbering prime few
  exact ⟨_, E.renumber number, E.isSheet consistent⟩

end TestableCodes.LocalLists
