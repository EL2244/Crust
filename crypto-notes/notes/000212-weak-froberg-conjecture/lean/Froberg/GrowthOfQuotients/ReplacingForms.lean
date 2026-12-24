import Froberg.GrowthOfQuotients.AdmissibleModules
import Froberg.GrowthOfQuotients.Powers
/-!
# Powers of matrices do as well as forms (Lemma 8.4)

The cokernel of a form is at least the defect δ(M, 1) of the module on which it acts, and by the marriage theorem a
power of a matrix attains this defect. So the forms can be replaced by powers of matrices, one at a time. For the same
reason h_D ≤ βᵢ(1).
-/
namespace Froberg.Dual
open Module
universe u

variable {F : Type u} [Field F]
variable {M : Type u} [AddCommGroup M] [Module F M]
variable {n : ℕ} {Λ : Type}

/-! ## Assigning a new matrix to a variable -/

/-- A direct sum of copies of `Z`, on which yᵢ acts as a new matrix of linear forms in the variables `v`. The old
action of yᵢ is kept as a spare variable. -/
noncomputable abbrev Admissible.assign [DecidableEq Λ] (Z : Admissible F n Λ) (i : Λ) {σ : Type} [Fintype σ]
    (v : σ → End F Z.M) (hv : ∀ q, v q ∈ Z.maps) {ρ : ℕ} (hρ : 0 < ρ)
    (c : σ → Matrix (Fin ρ) (Fin ρ) F) : Admissible F n Λ where
  M := Fin ρ → Z.M
  G := fun s => vectors (Fin ρ) (Z.G s)
  maps := {f | f = matrixOf c v ∨ ∃ g ∈ Z.maps, f = diag (Fin ρ) g}
  x := fun j => diag (Fin ρ) (Z.x j)
  y := fun l => if l = i then matrixOf c v else diag (Fin ρ) (Z.y l)
  free := Z.free.copies _
  commuting := ⟨by
      rintro _ (rfl | ⟨g, hg, rfl⟩)
      · exact lowersDegree_matrixOf c fun q => Z.commuting.lowers _ (hv q)
      · exact lowersDegree_diag _ (Z.commuting.lowers g hg),
    by
      rintro _ (rfl | ⟨g, hg, rfl⟩) _ (rfl | ⟨g', hg', rfl⟩)
      · exact Commute.refl _
      · exact (commute_diag_matrixOf c fun q => Z.commuting.commute _ hg' _ (hv q)).symm
      · exact commute_diag_matrixOf c fun q => Z.commuting.commute _ hg _ (hv q)
      · exact commute_diag _ (Z.commuting.commute _ hg _ hg')⟩
  x_mem := fun j => Or.inr ⟨_, Z.x_mem j, rfl⟩
  y_mem := fun l => by
    by_cases h : l = i
    · exact Or.inl (ite_eq_left h)
    · exact Or.inr ⟨_, Z.y_mem l, ite_eq_right h⟩
  pos := by
    rw [dim_vectors_fin]
    exact mul_pos (Nat.cast_pos.2 hρ) Z.pos

theorem Admissible.assign_rank [DecidableEq Λ] (Z : Admissible F n Λ) (i : Λ) {σ : Type} [Fintype σ]
    (v : σ → End F Z.M) (hv : ∀ q, v q ∈ Z.maps) {ρ : ℕ} (hρ : 0 < ρ)
    (c : σ → Matrix (Fin ρ) (Fin ρ) F) : (Z.assign i v hv hρ c).rank = ρ * Z.rank := dim_vectors_fin ρ (Z.G 0)

/-- The new quotient is the cokernel of the power of the new matrix on copies of Z^(i). -/
theorem Admissible.assign_quotient [DecidableEq Λ] (Z : Admissible F n Λ) {i : Λ} {σ : Type} [Fintype σ]
    (v : σ → End F Z.M) (hv : ∀ q, v q ∈ Z.maps) {ρ : ℕ} (hρ : 0 < ρ) (c : σ → Matrix (Fin ρ) (Fin ρ) F) {S : Finset Λ}
    (hi : i ∈ S) (d : Λ → ℕ) (D : ℕ) (φ : Fin ρ → Z.M) (h : φ ∈ (Z.assign i v hv hρ c).quotient S d D) :
    φ ∈ vectors (Fin ρ) (Z.quotient (S.erase i) d D) ∧ ((matrixOf c v : End F (Fin ρ → Z.M)) ^ d i) φ = 0 := by
  have h' : φ ∈ moduloPowers (vectors (Fin ρ) (Z.G D)) S
      (fun l => if l = i then (matrixOf c v : End F (Fin ρ → Z.M)) else diag (Fin ρ) (Z.y l)) d := h
  obtain ⟨homogeneous, killed⟩ := mem_moduloPowers.1 h'
  refine ⟨fun w hw => mem_moduloPowers.2 ⟨homogeneous w hw, fun l hl => ?_⟩, ?_⟩
  · have := killed l (Finset.mem_of_mem_erase hl)
    simp only [ite_eq_right (Finset.ne_of_mem_erase hl)] at this
    rw [← diag_pow_apply, this]
    rfl
  · simpa using killed i hi

/-- **Lemma 8.4(b).** h_D ≤ βᵢ(1). Let yᵢ act as the matrix whose power attains the defect of Z^(i). -/
theorem hInf_le_beta [DecidableEq Λ] [Infinite F] (S : Finset Λ) (d : Λ → ℕ) (i : Λ) (D : ℕ) (hi : i ∈ S) :
    hInf F n S d D ≤ beta F n (S.erase i) d D (d i) 1 := le_of_small 2 fun δ hδ => by
  obtain ⟨Z, σ, _, v, hv, hc⟩ := exists_defectLE_beta F n (S.erase i) d D (d i) zero_le_one hδ
  obtain ⟨ρ, c, hρ, h⟩ := power_of_matrix (fun a b => Z.commuting.commute _ (hv a) _ (hv b)) hc
    (mul_pos hδ Z.rank_pos)
  refine hInf_le (Z.assign i v hv hρ c) ?_
  rw [Admissible.assign_rank]
  refine le_trans ?_ (h.trans_eq (by ring))
  exact dim_mono (Z.assign_quotient v hv hρ c hi d D)

/-! ## Forms -/

section
variable {σ : Type} {x : σ → End F M}

/-- The forms of degree `k` in the maps `x`: the span of the products of `k` of them. -/
abbrev formsIn (x : σ → End F M) (k : ℕ) : Submodule F (End F M) := Submodule.span F (Set.range x) ^ k

theorem mul_mem_formsIn {d : ℕ} {f : End F M} (i : σ) (h : f ∈ formsIn x d) : x i * f ∈ formsIn x (d + 1) := by
  rw [formsIn, pow_succ']
  exact Submodule.mul_mem_mul (Submodule.subset_span ⟨i, rfl⟩) h

theorem one_mem_formsIn : (1 : End F M) ∈ formsIn x 0 := Submodule.one_le.1 le_rfl

/-- Induction over the degree of a form. -/
theorem formsIn_le (H : ℕ → Submodule F (End F M)) (one : 1 ∈ H 0) (mul : ∀ j i, ∀ f ∈ H j, x i * f ∈ H (j + 1))
    (d : ℕ) : formsIn x d ≤ H d := by
  induction d with
  | zero => exact Submodule.one_le.2 one
  | succ d ih =>
    rw [formsIn, pow_succ', Submodule.mul_le]
    exact fun a ha f hf => Submodule.span_le (p := (H (d + 1)).comap (.mulRight F f)) |>.2
      (Set.range_subset_iff.2 fun i => mul d i f (ih hf)) ha

theorem apply_mem_lowerBy {d : ℕ} {f : End F M} (hf : f ∈ formsIn x d) {P : Submodule F M} {m : M}
    (hm : m ∈ P) : f m ∈ lowerBy x d P :=
  formsIn_le (fun j => (lowerBy x j P).comap (LinearMap.applyₗ m)) hm (fun _ i _ h => mem_lowerOnce x i h) d hf

theorem diag_mem_formsIn (W : Type) {d : ℕ} {f : End F M} (hf : f ∈ formsIn x d) :
    diag W f ∈ formsIn (fun i => diag W (x i)) d :=
  let x' (i : σ) := diag W (x i)
  let onCopies : End F M →ₗ[F] End F (W → M) := ⟨⟨diag W, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  formsIn_le (fun j => (formsIn x' j).comap onCopies) (one_mem_formsIn (x := x'))
    (fun _ i f => mul_mem_formsIn (x := x') (f := diag W f) i) d hf

end

/-- The forms with indices in `A` have been replaced by powers of matrices, and the quotient by these
powers and the remaining forms has normalized dimension at most `b` in degree `D`. -/
def PartlyReplaced (F : Type u) [Field F] (n : ℕ) {Λ : Type} (A : Finset Λ) (d : Λ → ℕ) (D : ℕ) (b : ℝ) :
    Prop := ∃ (Z : Admissible F n Λ) (Φ : Λ → End F Z.M), (∀ l, Φ l ∈ formsIn Z.x (d l)) ∧
      dim (jointKernel (Z.quotient A d D) fun l : {l // l ∉ A} => Φ l.1) ≤ b * Z.rank

/-- One more form can be replaced, at an arbitrarily small cost. -/
theorem replace_one_form [Infinite F] {n : ℕ} {Λ : Type} [DecidableEq Λ] {A : Finset Λ} {i : Λ} (hi : i ∉ A) {d : Λ → ℕ}
    {D : ℕ} {b ε : ℝ} (h : PartlyReplaced F n A d D b) (hε : 0 < ε) : PartlyReplaced F n (insert i A) d D (b + ε) := by
  obtain ⟨Z, Φ, hΦ, h⟩ := h
  -- The cokernel of the i-th form is at least the defect of the quotient by the rest,
  have defect : DefectLE Z.x (jointKernel (Z.quotient A d D) fun l : {l // l ∉ insert i A} => Φ l.1) (d i) 1
      (b * Z.rank) := by
    intro P hP
    have := Submodule.finiteDimensional_of_le hP
    have count := dim_le_add P (jointKernel (Z.quotient A d D) fun l : {l // l ∉ A} => Φ l.1)
      (lowerBy Z.x (d i) P) (Φ i) (fun m hm h0 => ⟨(hP hm).1, fun l => by
        by_cases e : l.1 = i
        · exact (congrArg (fun l => Φ l m) e).trans h0
        · exact (hP hm).2 ⟨l.1, fun hl => (Finset.mem_insert.1 hl).elim e l.2⟩⟩)
      fun m hm => apply_mem_lowerBy (hΦ i) hm
    linarith
  -- and a power of a new matrix attains the defect.
  obtain ⟨ρ, c, hρ, attained⟩ := power_of_matrix Z.free.isGenerated.commute defect (mul_pos hε Z.rank_pos)
  refine ⟨Z.assign i Z.x Z.x_mem hρ c, fun l => diag (Fin ρ) (Φ l), fun l => diag_mem_formsIn (Fin ρ) (hΦ l),
    le_trans ?_ (attained.trans (le_of_eq (by rw [Admissible.assign_rank]; ring)))⟩
  refine dim_mono fun φ hφ => ?_
  obtain ⟨earlier, latest⟩ := Z.assign_quotient Z.x Z.x_mem hρ c (Finset.mem_insert_self i A) d D φ hφ.1
  rw [Finset.erase_insert hi] at earlier
  exact ⟨fun w hw => ⟨earlier w hw, fun l => congrFun (hφ.2 l) w⟩, latest⟩

/-- **Lemma 8.4(a).** No forms leave less than h_D in degree `D`. -/
theorem hInf_le_forms [Infinite F] {m : ℕ} (d : Fin m → ℕ) (Φ : Fin m → End F ((Fin n → ℕ) → F))
    (hΦ : ∀ l, Φ l ∈ formsIn (ringVar F n) (d l)) (D : ℕ) :
    hInf F n Finset.univ d D ≤ dim (jointKernel (ringComponent F n D) Φ) := by
  have replaced (A : Finset (Fin m)) :
      ∀ ε : ℝ, 0 < ε → PartlyReplaced F n A d D (dim (jointKernel (ringComponent F n D) Φ) + ε) := by
    induction A using Finset.induction_on with
    | empty =>
      refine fun ε hε => ⟨Admissible.base F n (Fin m), Φ, hΦ, ?_⟩
      rw [Admissible.base_rank, mul_one]
      refine le_add_of_le_of_nonneg ?_ hε.le
      exact dim_le_of_injective (Q := jointKernel (ringComponent F n D) Φ) .id
        (fun φ hφ => ⟨hφ.1.1, fun l => hφ.2 ⟨l, Finset.notMem_empty l⟩⟩) fun _ _ => id
    | insert i A hi ih =>
      intro ε hε
      have := replace_one_form hi (ih (ε / 2) (half_pos hε)) (half_pos hε)
      rwa [add_assoc, add_halves] at this
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨Z, Ψ, _, small⟩ := replaced Finset.univ ε hε
  refine hInf_le Z (le_trans (dim_mono fun φ hφ => ?_) small)
  exact ⟨hφ, fun l => (l.2 (Finset.mem_univ _)).elim⟩

end Froberg.Dual
