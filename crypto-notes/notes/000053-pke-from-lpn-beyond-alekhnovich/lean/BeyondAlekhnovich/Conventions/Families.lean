import BeyondAlekhnovich.Conventions.Rank

/-!
# Families of matrices and thin noise (Section 9.3)
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity

/-- The families whose members are numbered by `J` and have the rows `R` and the columns `C`. -/
abbrev Fam (J R C : Type) : Type := J → R → C → F2

variable {ι J K R C X Y R' C' : Type} {ε ε' : ℝ}

/-- The family `B ⋆ W` of (9.1), whose member `j` is `∑ k, B j k ⊗ W k`. -/
def kron [Fintype K] : (J → Fam K X Y) →ₗ[F2] Fam K R C →ₗ[F2] Fam J (X × R) (Y × C) :=
  F2.linearMap <| .mk' (fun B => F2.linearMap <| .mk' (fun W j r c => ∑ k, B j k r.1 c.1 * W k r.2 c.2)
    fun _ _ => by funext j r c; simp [mul_add, Finset.sum_add_distrib])
    fun _ _ => LinearMap.ext fun _ => by funext j r c; simp [add_mul, Finset.sum_add_distrib]

@[simp] theorem kron_apply [Fintype K] (B : J → Fam K X Y) (W : Fam K R C) (j : J) (r : X × R) (c : Y × C) :
    kron B W j r c = ∑ k, B j k r.1 c.1 * W k r.2 c.2 := rfl

/-- The family `L ⋆ W` when the entries of `L` are column vectors: each horizontal strip `(j, x)` of a member is a
combination of the members of `W`. -/
def strips [Fintype K] (L : J × X → K → F2) : Fam K R C →ₗ[F2] Fam J (X × R) C :=
  F2.linearMap <| .mk' (fun W j r c => ∑ k, L (j, r.1) k * W k r.2 c)
    fun _ _ => by funext j r c; simp [mul_add, Finset.sum_add_distrib]

@[simp] theorem strips_apply [Fintype K] (L : J × X → K → F2) (W : Fam K R C) (j : J) (r : X × R) (c : C) :
    strips L W j r c = ∑ k, L (j, r.1) k * W k r.2 c := rfl

/-- Renumbering or omitting members, rows and columns. -/
def restrict (f : K → J) (r : R' → R) (c : C' → C) : Fam J R C →ₗ[F2] Fam K R' C' :=
  F2.linearMap (.mk' (fun T k x y => T (f k) (r x) (c y)) fun _ _ => rfl)

@[simp] theorem restrict_apply (f : K → J) (r : R' → R) (c : C' → C) (T : Fam J R C) (k : K) (x : R') (y : C') :
    restrict f r c T k x y = T (f k) (r x) (c y) := rfl

theorem restrict_surjective {f : K → J} {r : R' → R} {c : C' → C} (hf : f.Injective) (hr : r.Injective)
    (hc : c.Injective) : Function.Surjective (restrict f r c) := fun T =>
  ⟨f.extend (fun k => r.extend (fun x => c.extend (T k x) 0) 0) 0, by
    funext k x y
    simp [hf.extend_apply, hr.extend_apply, hc.extend_apply]⟩

variable [Fintype J] [Fintype K] [Fintype R] [Fintype C] [Fintype R'] [Fintype C'] {F F' : Fam J R C}

/-- **Thin noise** (Definition 9.3): the members are `P₁ Q₁ⱼ + Q₂ⱼ P₂`, and each arm of this border is at most a
fraction `ε` of its side. Here `A` is the matrix of all `P₁ Q₁ⱼ` laid side by side, and `B` is that of the transposes of
the `Q₂ⱼ P₂`. -/
def Thin (ε : ℝ) (F : Fam J R C) : Prop :=
  ∃ (A : R → J × C → F2) (B : C → J × R → F2), Narrow ε A ∧ Narrow ε B ∧ ∀ j r c, F j r c = A r (j, c) + B c (j, r)

namespace Thin

/-- Criterion (i) of Section 13: the columns of all members lie in one small space. -/
theorem of_columns (hε : 0 ≤ ε) (h : Narrow ε fun r (p : J × C) => F p.1 r p.2) : Thin ε F :=
  ⟨_, 0, h, .zero hε, by simp⟩

theorem of_rows (hε : 0 ≤ ε) (h : Narrow ε fun c (p : J × R) => F p.1 p.2 c) : Thin ε F :=
  ⟨0, _, .zero hε, h, by simp⟩

theorem zero (hε : 0 ≤ ε) : Thin ε (0 : Fam J R C) := of_columns hε (.zero hε)

theorem mono (h : Thin ε F) (le : ε ≤ ε') : Thin ε' F :=
  let ⟨A, B, hA, hB, h⟩ := h
  ⟨A, B, hA.mono le, hB.mono le, h⟩

theorem congr (h : Thin ε F) (e : ∀ j r c, F' j r c = F j r c) : Thin ε F' := funext₃ e ▸ h

theorem eq_zero (h : Thin 0 F) : F = 0 := by
  obtain ⟨A, B, hA, hB, h⟩ := h
  funext j r c
  simp [h, (RankLE.mono hA (zero_mul _).le).eq_zero, (RankLE.mono hB (zero_mul _).le).eq_zero]

theorem transpose (h : Thin ε F) : Thin ε fun j c r => F j r c :=
  let ⟨A, B, hA, hB, h⟩ := h
  ⟨B, A, hB, hA, fun _ _ _ => (h ..).trans (add_comm ..)⟩

/-- Lemma 9.4(a). -/
theorem add (h : Thin ε F) (h' : Thin ε' F') : Thin (ε + ε') (F + F') := by
  obtain ⟨A, B, hA, hB, h⟩ := h
  obtain ⟨A', B', hA', hB', h'⟩ := h'
  exact ⟨_, _, hA.add hA', hB.add hB', fun j r c => by simp only [Pi.add_apply, h, h']; ring⟩

theorem sum (s : Finset ι) {F : ι → Fam J R C} {ε : ι → ℝ} (h : ∀ i ∈ s, Thin (ε i) (F i)) :
    Thin (∑ i ∈ s, ε i) (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero le_rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun k hk => h k (by simp [hk]))

theorem restrict (h : Thin ε F) (f : K → J) (r : R' → R) (c : C' → C) (rows : Fintype.card R = Fintype.card R')
    (columns : Fintype.card C = Fintype.card C') : Thin ε (restrict f r c F) :=
  let ⟨_, _, hA, hB, h⟩ := h
  ⟨_, _, hA.reindex r (Prod.map f c) rows, hB.reindex c (Prod.map f r) columns, fun _ _ _ => h ..⟩

/-- Lemma 9.4(b), with the digits in any order: the rows `R'` split into `R` and `X`, and the columns `C'` into `C` and
`Y`. -/
theorem kron_along [Fintype X] [Fintype Y] (h : Thin ε F) (B : K → Fam J X Y) (r : R' → R) (x : R' → X)
    (c : C' → C) (y : C' → Y) (rows : Fintype.card R * Fintype.card X = Fintype.card R')
    (columns : Fintype.card C * Fintype.card Y = Fintype.card C') :
    Thin ε fun k a b => ∑ j, B k j (x a) (y b) * F j (r a) (c b) := by
  obtain ⟨A₁, A₂, h₁, h₂, h⟩ := h
  refine ⟨_, _, h₁.kron r x rows (fun j (p : K × C') => (j, c p.2)) fun j a p => B p.1 j a (y p.2),
    h₂.kron c y columns (fun j (p : K × R') => (j, r p.2)) fun j b p => B p.1 j (x p.2) b, fun k a b => ?_⟩
  simp only [h, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem kron [Fintype X] [Fintype Y] (h : Thin ε F) (B : K → Fam J X Y) : Thin ε (kron B F) :=
  h.kron_along B Prod.snd Prod.fst Prod.snd Prod.fst (by simp [mul_comm]) (by simp [mul_comm])

/-- Combinations of the members stay inside the border. -/
theorem combinations (h : Thin ε F) (B : K → J → F2) : Thin ε fun k r c => ∑ j, B k j * F j r c :=
  h.kron_along (fun k j (_ _ : Unit) => B k j) id (fun _ => ()) id (fun _ => ()) (by simp) (by simp)

theorem strips [Fintype X] (h : Thin ε F) (L : K × X → J → F2) : Thin ε (strips L F) :=
  h.kron_along (fun k j x (_ : Unit) => L (k, x) j) Prod.snd Prod.fst id (fun _ => ()) (by simp [mul_comm]) (by simp)

end Thin

/-- The space `𝒜` is spanned by a list of thin families, each of width at most `ρ`, whose widths add up to at most
`total`. -/
def ThinlySpanned (ρ total : ℝ) (𝒜 : Submodule F2 (Fam J R C)) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (A : κ → Fam J R C) (width : κ → ℝ), 𝒜 = Submodule.span F2 (Set.range A) ∧
    (∀ c, Thin (width c) (A c) ∧ 0 ≤ width c ∧ width c ≤ ρ) ∧ ∑ c, width c ≤ total

namespace ThinlySpanned
variable {ρ ρ' t t' : ℝ} {𝒜 𝒜' : Submodule F2 (Fam J R C)}

theorem of_list [Fintype ι] {A : ι → Fam J R C} (hρ : 0 ≤ ρ) (h : ∀ c, Thin ρ (A c)) :
    ThinlySpanned ρ (Fintype.card ι * ρ) (Submodule.span F2 (Set.range A)) :=
  ⟨ι, inferInstance, A, fun _ => ρ, rfl, fun c => ⟨h c, hρ, le_rfl⟩, by simp⟩

theorem bot : ThinlySpanned ρ 0 (⊥ : Submodule F2 (Fam J R C)) :=
  ⟨Fin 0, inferInstance, 0, 0, Eq.symm (Submodule.span_eq_bot.2 (by simp)), fun c => c.elim0, by simp⟩

theorem mono (h : ThinlySpanned ρ t 𝒜) (hρ : ρ ≤ ρ') (ht : t ≤ t') : ThinlySpanned ρ' t' 𝒜 :=
  let ⟨κ, _, A, w, span, thin, sum⟩ := h
  ⟨κ, _, A, w, span, fun c => ⟨(thin c).1, (thin c).2.1, (thin c).2.2.trans hρ⟩, sum.trans ht⟩

theorem sup (h : ThinlySpanned ρ t 𝒜) (h' : ThinlySpanned ρ t' 𝒜') : ThinlySpanned ρ (t + t') (𝒜 ⊔ 𝒜') := by
  obtain ⟨κ, _, A, w, rfl, thin, sum⟩ := h
  obtain ⟨κ', _, A', w', rfl, thin', sum'⟩ := h'
  refine ⟨κ ⊕ κ', inferInstance, Sum.elim A A', Sum.elim w w', ?_, Sum.rec thin thin',
    by simpa [Fintype.sum_sum_type] using add_le_add sum sum'⟩
  rw [← Submodule.span_union, Set.Sum.elim_range]

theorem map (h : ThinlySpanned ρ t 𝒜) (Λ : Fam J R C →ₗ[F2] Fam K R' C')
    (hΛ : ∀ ε F, 0 ≤ ε → Thin ε F → Thin ε (Λ F)) : ThinlySpanned ρ t (𝒜.map Λ) := by
  obtain ⟨κ, _, A, w, rfl, thin, sum⟩ := h
  exact ⟨κ, _, Λ ∘ A, w, by rw [Submodule.map_span, Set.range_comp],
    fun c => ⟨hΛ _ _ (thin c).2.1 (thin c).1, (thin c).2⟩, sum⟩

theorem eq_bot (h : ThinlySpanned 0 t 𝒜) : 𝒜 = ⊥ := by
  obtain ⟨κ, _, A, w, rfl, thin, -⟩ := h
  exact Submodule.span_eq_bot.2 fun _ ⟨c, e⟩ => e ▸ ((thin c).1.mono (thin c).2.2).eq_zero

end ThinlySpanned

end BeyondAlekhnovich
