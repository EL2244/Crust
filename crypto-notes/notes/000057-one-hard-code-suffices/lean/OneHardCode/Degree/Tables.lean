import OneHardCode.Degree.Monomials
import OneHardCode.Objects.Masks

/-!
# A polynomial in a masked string is a sum of few table entries

Mask a string by a syndrome. Each of its bits becomes a sum with one term for each error, so a product of `D` bits becomes a sum
of terms that depend on the positions of `D` errors only. If `D` is close to the number of errors, there are few sets of `D`
errors. The paper collects the terms by Möbius inversion. Here each term is simply assigned to one set that contains its errors.
-/

noncomputable section
namespace OneHardCode
open Complexity Fintype

variable {Ω N I D Bit 𝒯 Γ G : Type} [Fintype N] [Fintype I] [Fintype D] [Fintype Bit] [Fintype 𝒯] [Fintype Γ] [Fintype G]
  {n r w d k m : ℕ} {ε : ℝ}

/-- All products of entries of `x` with one factor for each element of `D`. -/
def tensorPow (D : Type) [Fintype D] (x : N → F2) : (D → N) → F2 := fun κ => ∏ j, x (κ j)

/-- If one variable is always 1, every polynomial is a linear function of a tensor power. -/
theorem exists_form {v : Ω → N → F2} {f : Ω → F2} (h : HasDegreeLEIn v f d) (i₀ : N) (one : ∀ x, v x i₀ = 1) :
    ∃ c : (Fin d → N) → F2, ∀ x, f x = codeword c (tensorPow (Fin d) (v x)) := by
  suffices f ∈ code fun (κ : Fin d → N) x => tensorPow (Fin d) (v x) κ by
    obtain ⟨c, rfl⟩ := mem_code.1 this
    exact ⟨c, fun x => by simp [codeword_def, Finset.sum_apply, mul_comm]⟩
  induction h using HasDegreeLEIn.induction with
  | const a d =>
    exact (congrArg (· ∈ _) (funext fun x => by simp [tensorPow, one])).mp
      (Submodule.smul_mem _ a (self_mem_code (fun (κ : Fin d → N) x => tensorPow (Fin d) (v x) κ) fun _ => i₀))
  | add f g d _ _ hf hg => exact Submodule.add_mem _ hf hg
  | mul_coord f d i _ ih =>
    refine (Submodule.map_span_le (LinearMap.mulRight F2 (v · i)) _ _).2 (Set.forall_mem_range.2 fun κ => ?_) ⟨f, ih, rfl⟩
    exact (congrArg (· ∈ _) (funext fun x => (Fin.prod_univ_succ _).trans (mul_comm _ _))).mp
      (self_mem_code (fun (κ : Fin (d + 1) → N) x => tensorPow (Fin (d + 1)) (v x) κ) (Fin.cons i κ))

/-- Every tuple takes its values among those of one of the tuples `e T`. -/
def CoversTuples (e : 𝒯 → D → I) : Prop := ∀ τ : D → I, ∃ T, ∀ j, ∃ j', e T j' = τ j

theorem exists_coversTuples (D I : Type) [Fintype D] [Nonempty I] : ∃ e : Small I (card D) → D → I, CoversTuples e := by
  classical
  let values (τ : D → I) : Small I (card D) := ⟨Finset.univ.image τ, Finset.card_image_le⟩
  refine ⟨Function.invFun values, fun τ => ⟨values τ, fun j => ?_⟩⟩
  have : τ j ∈ (values (Function.invFun values (values τ))).1 := by
    rw [Function.invFun_eq (f := values) ⟨τ, rfl⟩]
    exact Finset.mem_image_of_mem τ (Finset.mem_univ j)
  exact (Finset.mem_image.1 this).imp fun _ h => h.2

theorem Masks.more_errors {w' : ℕ} (h : Masks n r w ε) (le : w ≤ w') : Masks n r w' ε :=
  Hides.imp h fun _ _ ⟨e, sparse, eq⟩ => ⟨e, sparse.trans le, eq⟩

theorem MaskFamily.constant_pos {C : ℕ} (h : MaskFamily C) : 0 < C := by
  obtain ⟨k, ⟨B, lower, -⟩, large⟩ := (Filter.Eventually.and h (Filter.eventually_ge_atTop 2)).exists
  refine Nat.pos_of_ne_zero ?_
  rintro rfl
  simp at lower
  omega

/-- Masking, with one public list for each error and no offset. -/
theorem Masks.lists [Nonempty I] (h : Masks n r (card I) ε) (fits : card N ≤ r) (A : Type) [Fintype A] (large : n < card A) :
    Hides ε fun (x : N → F2) (list : I → A → N → F2) => ∃ σ : I → A, x = ∑ i, list i (σ i) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty I›
  refine (h.columns (N → F2) (by simpa using fits) A large).map id (fun p i a => (if i = i₀ then p.2 else 0) + p.1 a)
    fun x p ⟨σ, eq⟩ => ⟨fun i => σ (equivFin I i), ?_⟩
  rw [Finset.sum_add_distrib, (equivFin I).sum_comp fun i => p.1 (σ i)]
  simpa using eq

/-- After masking, a tensor power is the sum of one entry from each of the public tables. The address in table `T` consists of the
positions `σ` of the errors that `T` names. -/
theorem Masks.tables [Nonempty I] (h : Masks n r (card I) ε) (fits : card N ≤ r) (large : n < 2 ^ card Bit) {e : 𝒯 → D → I}
    (cover : CoversTuples e) :
    Hides (((card I * (2 ^ card Bit * card N)) ^ card D * card D + 1 : ℕ) * ε)
      fun (x : N → F2) (table : 𝒯 → (D × Bit → F2) → (D → N) → F2) =>
        ∃ σ : I → Bit → F2, tensorPow D x = ∑ T, table T fun q => σ (e T q.1) q.2 := by
  classical
  choose owner place found using cover
  have products : Ands (fun (list : I → (Bit → F2) → N → F2) (t : D → I × (Bit → F2) × N) =>
      ∏ j, list (t j).1 (t j).2.1 (t j).2.2) _ :=
    .pi fun t => .prod Finset.univ fun j => .affine fun list : I → (Bit → F2) → N → F2 => list (t j).1 (t j).2.1 (t j).2.2
  refine ((h.lists fits (Bit → F2) (by simpa using large)).map_ands id
    (products.post fun z (T : 𝒯) (y : D × Bit → F2) (κ : D → N) =>
      ∑ τ : D → I, if owner τ = T then z fun j => (τ j, fun b => y (place τ j, b), κ j) else 0) ?_).mono (by simp)
  rintro _ list ⟨σ, rfl⟩
  refine ⟨σ, funext fun κ => ?_⟩
  simp only [tensorPow, Finset.sum_apply]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, found]
  exact Fintype.prod_sum _

/-- The short string that is made from the positions of the errors, which come in groups `Γ`. An entry is a product of at most
eight monomials of degree at most `m`, each in the position of one error of one group. -/
def shortString (m : ℕ) (σ : Γ × G → Bit → F2) (q : Γ × Small (G × Small Bit m) 8) : F2 :=
  ∏ i ∈ q.2.1, ∏ b ∈ i.2.1, σ (q.1, i.1) b

/-- A polynomial of low degree in the positions of a few errors has a still lower degree in the short string. -/
theorem degree_in_shortString (e : D → Γ × G) {f : (D × Bit → F2) → F2} (h : HasDegreeLE f k) (pos : 0 < m) :
    HasDegreeLEIn (shortString m) (fun σ : Γ × G → Bit → F2 => f fun q => σ (e q.1) q.2) (card Γ + (card D + k / m) / 8) :=
  degree_in_groups (v := fun (σ : Γ × G → Bit → F2) (q : Γ × G × Small Bit m) => ∏ b ∈ q.2.2.1, σ (q.1, q.2.1) b)
    ((degree_in_groups h pos).comp_affine (g := fun (σ : Γ × G → Bit → F2) q => σ (e q.1) q.2)
      fun q => .coord ((e q.1).1, (e q.1).2, q.2)) (by norm_num)

end OneHardCode
