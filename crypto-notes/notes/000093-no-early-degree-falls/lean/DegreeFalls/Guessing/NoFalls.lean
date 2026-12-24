import DegreeFalls.Guessing.Cost
import DegreeFalls.Guessing.Equations
import DegreeFalls.Guessing.Rectangles

/-!
# From regularity to degree falls (Section 11.1)

Both parts of Lemma 11.1 are cases of the lifting lemma. With the inclusion (11.1), they give the conclusions of the
theorems on MinRank for any matrices whose bilinear parts withstand guessing.
-/

namespace DegreeFalls.MinRank
open Finset Λ

variable {M K r κ : ℕ} {T₀ : Matrix (Fin M) (Fin M) 𝔽₂} {T : Fin K → Matrix (Fin M) (Fin M) 𝔽₂} {τ σ : Subcube K r κ}
  {𝒟 ℰ : Set (Multidegree κ)} {P : BoolPoly (Unknown K r κ)} {f : Bilinears M K r}

private theorem toBidegree_equationDegree (p : Fin κ × Fin M) : toBidegree (equationDegree p) = (1, 1) := by
  simp [toBidegree_apply, equationDegree]

/-- Regularity up to a bidegree gives regularity of the restricted forms in each multidegree with this bidegree. -/
private theorem regular_in_multidegree {ω : Multidegree κ} {Δ : Set (Finset (Unknown K r κ))}
    (free : ∀ t ∈ Δ, t ⊆ τ.fixedᶜ)
    (reg : Regular bidegree (fun _ => (1, 1)) (Set.Iic (toBidegree ω)) (outside 𝔽₂ Δ) (copies κ f) univ) :
    Regular Unknown.degree equationDegree {ω} (outside 𝔽₂ Δ)
      (fun p => part {t | t ⊆ τ.fixedᶜ} (copies κ f p)) univ := by
  refine (reg.regrade fun p _ s _ (eq : _ = ω) => ?_).congr fun p _ => ?_
  · rw [← eq, map_add, toBidegree_degree, toBidegree_equationDegree]
    exact le_refl (_ : ℕ × ℕ)
  · rw [← neg_sub, sub_eq_of_eq_add' (part_add_part_compl _ _).symm]
    exact neg_mem (map_mem_of_supported LinearMap.id (N := (outside 𝔽₂ Δ).restrictScalars 𝔽₂) (part_mem_supported _ _)
      fun t ht => monomial_mem_outside (mt (free t) ht))

/-- If the forms are regular in the multidegrees `𝒟`, then a member of `Mac(𝒟)` whose own multidegrees are in `ℰ` lies
in `Mac(ℰ)`. -/
theorem mem_mac_of_regOn (h : r ≤ M) (h𝒟 : IsLowerSet 𝒟) (hℰ : IsLowerSet ℰ)
    (reg : ∀ ω ∈ 𝒟, ∃ k l, RegOn (copies κ (bilinearParts h T)) τ.fixedᶜ τ.fixedᶜ k (toBidegree ω).1 l (toBidegree ω).2)
    (mem : P ∈ τ.Mac (kipnisShamir r κ T₀ T) 𝒟) (degrees : P ∈ BoolPoly.supported {s | multidegree s ∈ ℰ}) :
    P ∈ τ.Mac (kipnisShamir r κ T₀ T) ℰ := by
  rw [Subcube.mac_eq_products] at mem ⊢
  refine (τ.hasTopForms (hasTopForms_kipnisShamir h T₀ T)).mem_products h𝒟 hℰ (fun ω hω => ?_) mem degrees
  obtain ⟨k, l, reg⟩ := reg ω hω
  exact regular_in_multidegree (fun _ => id) (reg.whole (graded_copies _ _))

/-- **Lemma 11.1(a).** If the forms are regular in the multidegrees `𝒟`, then `Mac(𝒟)` contains no degree fall. -/
theorem not_isDegreeFall (h : r ≤ M) (h𝒟 : IsLowerSet 𝒟)
    (reg : ∀ ω ∈ 𝒟, ∃ k l, RegOn (copies κ (bilinearParts h T)) τ.fixedᶜ τ.fixedᶜ k (toBidegree ω).1 l (toBidegree ω).2)
    (mem : P ∈ τ.Mac (kipnisShamir r κ T₀ T) 𝒟) : ¬ τ.IsDegreeFall (kipnisShamir r κ T₀ T) P := by
  have free : P ∈ BoolPoly.supported {s | s ⊆ τ.fixedᶜ} := by
    refine products_le (fun p s hs => ?_) (τ.mac_eq_products _ _ ▸ mem)
    exact BoolPoly.mul_mem_supported (BoolPoly.monomial_mem_supported hs)
      ((τ.hasTopForms (hasTopForms_kipnisShamir h T₀ T)).terms p) fun s hs t ht => union_subset hs.1 ht.1
  rw [BoolPoly.mem_supported_iff_monomials] at free
  refine not_not.2 (mem_mac_of_regOn h h𝒟 (lowerClosure _).lower reg mem
    (BoolPoly.mem_supported_iff_monomials.2 fun s hs => subset_lowerClosure ⟨s, hs, ?_⟩))
  rw [sdiff_eq_self_of_disjoint (subset_compl_iff_disjoint_right.1 (free s hs))]

/-- **Lemma 11.1(b).** Let all multidegrees in `𝒟` be good for `E`. If a member of `Mac(𝒟)` has its bidegrees in `E`
when only the unknowns that `σ` leaves free are counted, then its restriction to `σ` lies in `Mac(E)`. -/
theorem restrict_mem_mac (h : r ≤ M) (h𝒟 : IsLowerSet 𝒟) {E : Set (ℕ × ℕ)} (hE : IsLowerSet E)
    (sub : σ.points ⊆ τ.points) (good : ∀ ω ∈ 𝒟,
      IsGood (RegOn (copies κ (bilinearParts h T)) τ.fixedᶜ σ.fixedᶜ) E (toBidegree ω).1 (toBidegree ω).2)
    (mem : P ∈ τ.Mac (kipnisShamir r κ T₀ T) 𝒟) (degrees : ∀ s ∈ P.monomials, degree bidegree (s \ σ.fixed) ∈ E) :
    σ.restrict P ∈ σ.Mac (kipnisShamir r κ T₀ T) (toBidegree ⁻¹' E) := by
  have tops := τ.hasTopForms (hasTopForms_kipnisShamir h T₀ T)
  have split (s : Finset (Unknown K r κ)) : degree bidegree s = marks σ.fixed s + marks σ.fixedᶜ s := by
    rw [marks, marks, sdiff_compl, inf_eq_inter, ← degree_union _ (disjoint_sdiff_inter _ _), sdiff_union_inter]
  rw [Subcube.mac_eq_products] at mem ⊢
  -- The polynomial can be written without high products.
  have low := tops.mem_products_low (Low := {t | marks σ.fixed t ∈ E})
    (low := fun _ => {s | marks σ.fixed s + (1, 1) ∈ E}) h𝒟
    (products_le fun p s hs => ?terms) (fun ω hω => ?regular) mem
    (BoolPoly.mem_supported_iff_monomials.2 degrees)
  case terms =>
    refine BoolPoly.mul_mem_supported (BoolPoly.monomial_mem_supported hs) (tops.terms p) ?_
    rintro s hs t ⟨-, -, below⟩
    have small := toBidegree_mono below
    rw [toBidegree_degree, toBidegree_equationDegree] at small
    exact hE (marks_union_le.trans (add_le_add le_rfl (marks_le_degree.trans small))) hs
  case regular =>
    refine ⟨_, isLowerSet_withMarks (isLowerSet_highMarks hE (toBidegree ω).1 (toBidegree ω).2 0 0) τ.fixedᶜ σ.fixedᶜ,
      regular_in_multidegree (fun _ => And.left) ((good ω hω).regular (graded_copies _ _) hE), ?_, ?_⟩
    · rintro p s ⟨⟨free, rfl⟩, killed⟩
      rw [map_add, toBidegree_degree, toBidegree_equationDegree, split, add_right_comm] at killed
      refine by_contra fun high => killed ⟨free, by simp, by simp, ?_⟩
      simp only [Prod.fst_add, Prod.snd_add, Nat.add_sub_cancel]
      exact high
    · rintro t low rfl ⟨-, -, -, high⟩
      rw [toBidegree_degree, split] at high
      exact high (by simpa using low)
  -- Each of the other products restricts to a member of `Mac(E)`.
  refine (Submodule.mem_comap (f := σ.restrictₗ) (x := P)).1 (products_le (fun p s hs => ?_) low)
  rw [Submodule.mem_comap]
  change σ.restrict (BoolPoly.monomial s * τ.restrict (kipnisShamir r κ T₀ T p.1 p.2)) ∈ _
  rw [Subcube.restrict_mul, Subcube.restrict_restrict sub]
  refine mul_mem_products (i := p) (Subcube.restrict_mem_supported (BoolPoly.monomial_mem_supported hs) fun s hs =>
    ⟨subset_compl_iff_disjoint_right.2 sdiff_disjoint, ?_⟩)
  rwa [Set.mem_preimage, map_add, toBidegree_degree, toBidegree_equationDegree]

/-- By Lemma 10.2, the property `Reg` for the coordinates that are free in all kernel vectors extends to all free
unknowns. -/
private theorem regOn_of_reg {k a l b : ℕ} (reg : Reg f τ.freeX σ.freeX τ.freeY σ.freeY k a l b) :
    RegOn (copies κ f) τ.fixedᶜ σ.fixedᶜ k a l b := by
  have sub (τ : Subcube K r κ) : τ.freeX.disjSum (univ ×ˢ τ.freeY) ⊆ τ.fixedᶜ := by
    rintro (x | ⟨j, y⟩) <;> simp +contextual [Subcube.freeX, Subcube.freeY]
  exact (reg κ).mono (graded_copies κ f) (sub τ) (sub σ)

private theorem WithstandsGuessing.isGood {θ : ℕ} (withstands : WithstandsGuessing θ f) (sub : τ.fixed ⊆ σ.fixed)
    (few : #σ.fixed < θ) {d : ℕ × ℕ} (hd : d ∈ cheap K r θ #τ.fixed) :
    IsGood (RegOn (copies κ f) τ.fixedᶜ σ.fixedᶜ) (cheap K r θ #σ.fixed) d.1 d.2 := by
  obtain ⟨k, l, hk, out, corner, columns, rows⟩ := withstands _ _ τ.freeX σ.freeX τ.freeY σ.freeY (card_le_card sub) few
    (fun x => by simpa [Subcube.freeX] using mt (@sub _))
    (fun y => by simpa [Subcube.freeY] using forall_imp fun j => mt (@sub (.inr (j, y))))
    τ.le_card_free σ.le_card_free d.1 d.2 hd
  exact ⟨k, l, hk, out, regOn_of_reg corner, fun i hi => (columns i hi).imp fun _ => And.imp_right regOn_of_reg,
    fun j hj hb => (rows j hj hb).imp fun _ => And.imp_right regOn_of_reg⟩

/-- **The conclusion of Theorem 9.2** holds if the bilinear parts withstand guessing. -/
theorem noCheapFall_of_withstands {θ : ℕ} (h : r ≤ M) (hK : θ < K) (hr : θ < r)
    (withstands : WithstandsGuessing θ (bilinearParts h T)) : NoCheapFall r θ T := by
  intro T₀ κ _ g τ 𝒟 h𝒟 cost P mem
  have reg (τ : Subcube K r κ) (few : #τ.fixed < θ) {d : ℕ × ℕ} (hd : d ∈ cheap K r θ #τ.fixed) :
      ∃ k l, RegOn (copies κ (bilinearParts h T)) τ.fixedᶜ τ.fixedᶜ k d.1 l d.2 := by
    obtain ⟨k, l, -, -, corner, -⟩ := withstands.isGood Subset.rfl few hd
    exact ⟨k, l, corner⟩
  have cheap𝒟 (ω) (hω : ω ∈ 𝒟) := Subcube.toBidegree_mem_cheap hK hr h𝒟 cost hω
  refine ⟨not_isDegreeFall h h𝒟 (fun ω hω => reg τ (Subcube.card_fixed_lt cost) (cheap𝒟 ω hω)) mem,
    fun σ ℰ sub hℰ cost degrees => ?_⟩
  have few := Subcube.card_fixed_lt cost
  have degrees (s) (hs : s ∈ P.monomials) : multidegree (s \ σ.fixed) ∈ ℰ := degrees (subset_lowerClosure ⟨s, hs, rfl⟩)
  -- The restriction lies in the row space for all cheap bidegrees, and it is not a degree fall there.
  have restricted := restrict_mem_mac h h𝒟 (isLowerSet_cheap K r θ #σ.fixed) sub
    (fun ω hω => withstands.isGood (fun v hv => (Subcube.points_subset_iff.1 sub v hv).1) few (cheap𝒟 ω hω)) mem
    fun s hs => toBidegree_degree (s \ σ.fixed) ▸ Subcube.toBidegree_mem_cheap hK hr hℰ cost (degrees s hs)
  exact mem_mac_of_regOn h ((isLowerSet_cheap K r θ _).preimage toBidegree_mono) hℰ (fun _ => reg σ few) restricted
    (Subcube.restrict_mem_supported (A := {s | s ∈ P.monomials})
      (BoolPoly.mem_supported_iff_monomials.2 fun _ => id) degrees)

/-- **The last claim of Theorem 9.3** holds if the bilinear parts are regular up to the total degree `D` after any `w`
variables are guessed. -/
theorem noLowFall_of_reg {w : ℕ} {D : ℝ} (h : r ≤ M)
    (reg : ∀ (X : Finset (Fin K)) (Y : Finset (Fin r)) (a b : ℕ), K + r ≤ #X + #Y + w → (a + b : ℕ) ≤ D →
      Reg (bilinearParts h T) X X Y Y 0 a 0 b) : NoLowFall r w D T := by
  intro T₀ κ _ g τ few P mem
  refine not_isDegreeFall h (fun _ _ le low => ?_) (fun ω hω => ?_) mem
  · exact (Nat.cast_le.2 (Nat.add_le_add le.1 (Fintype.sum_mono le.2))).trans low.out
  · exact ⟨0, 0, regOn_of_reg (reg _ _ _ _ (τ.le_card_free.trans (by omega)) hω)⟩

end DegreeFalls.MinRank
