import Shared.Quantum.Permutation.Degree
import Shared.Quantum.Permutation.Polar

/-! # The construction of Kim's embedding

The marginal of a vector `ψ` at a database `I` is the sum of its amplitudes over all φ ⊇ I. Split `ψ` into its parts of
each exact degree `t`, and list the marginals of that part at the databases of size `t`. This map is injective, and `W` is
the isometry of its polar decomposition. Doing the same with only the databases that are defined at `z` gives `Wz z`.

All of this works for any oracle. Only the estimate `Embedding.Close` is special to permutations. -/

noncomputable section
namespace Shared.Quantum.Kim
open Matrix Finset IdealOracle
variable {Φ Z A E : Type} [Fintype Φ] (O : IdealOracle Φ Z A E)

/-- The sum of the amplitudes of all φ ⊇ I. -/
def marginal (ψ : Ket Φ) (I : Finset E) : ℂ := O.completions I ⬝ᵥ ψ

theorem marginal_of_not_isDatabase {O : IdealOracle Φ Z A E} (ψ : Ket Φ) {I : Finset E} (h : ¬O.IsDatabase I) :
    marginal O ψ I = 0 := by
  rw [marginal, completions_of_not_isDatabase h, zero_dotProduct]

theorem sum_marginal_insert [DecidableEq E] [Fintype A] (ψ : Ket Φ) (z : Z) (J : Finset E) :
    ∑ a ∈ O.answers z J, marginal O ψ (insert (O.entry z a) J) = marginal O ψ J := by
  rw [marginal, ← sum_completions_insert z J, sum_dotProduct]; rfl

open Classical in
/-- Lists the marginals at the databases in `S` with fewer than `t` entries. -/
def marginalsBelow (S : Finset E → Prop) (t : ℕ) : Matrix (Finset E) Φ ℂ :=
  of fun I φ => if S I ∧ #I < t then O.completions I φ else 0

variable [DecidableEq Φ] [Fintype E] (S : Finset E → Prop)

/-- The projector on the vectors for which all these marginals vanish. It keeps the parts of degree `t` and above. -/
def above (t : ℕ) : Op Φ := kernelProjection (marginalsBelow O S t)

open Classical in
/-- Lists, for each `I` in `S`, the marginal at `I` of the part of degree `#I`. -/
def leading : Matrix (Finset E) Φ ℂ := of fun I φ => if S I then (O.completions I ᵥ* above O S #I) φ else 0

/-- `W` if `S` holds all databases, and `Wz z` if it holds those that are defined at `z`. -/
def embed : Matrix (Finset E) Φ ℂ := polarPart (leading O S)

/-- `ψ` has the exact degree `t`, measured with the databases in `S`. -/
def HasLevel (t : ℕ) (ψ : Ket Φ) : Prop := above O S t *ᵥ ψ = ψ ∧ above O S (t + 1) *ᵥ ψ = 0

variable {O S} {s t : ℕ} {ψ : Ket Φ} {I : Finset E}

/-! ## Splitting by degree -/

theorem above_eq_self : above O S t *ᵥ ψ = ψ ↔ ∀ I, S I → #I < t → marginal O ψ I = 0 := by
  rw [above, kernelProjection_mulVec_eq_self, funext_iff]
  refine forall_congr' fun I => ?_
  by_cases hS : S I <;> by_cases ht : #I < t <;> simp [marginalsBelow, marginal, mulVec, dotProduct, hS, ht]

theorem marginal_above (ψ : Ket Φ) (hS : S I) (ht : #I < t) : marginal O (above O S t *ᵥ ψ) I = 0 :=
  above_eq_self.1 ((kernelProjection_mulVec_eq_self _).2 (mulVec_kernelProjection _ ψ)) I hS ht

theorem conjTranspose_above : (above O S t)ᴴ = above O S t := conjTranspose_kernelProjection _

theorem above_above_of_le (h : s ≤ t) (ψ : Ket Φ) : above O S s *ᵥ above O S t *ᵥ ψ = above O S t *ᵥ ψ :=
  above_eq_self.2 fun _ hS hs => marginal_above ψ hS (hs.trans_le h)

theorem above_above_of_ge (h : s ≤ t) (ψ : Ket Φ) : above O S t *ᵥ above O S s *ᵥ ψ = above O S t *ᵥ ψ := by
  have : above O S s * above O S t = above O S t := ext_ket fun φ => by rw [← mulVec_mulVec, above_above_of_le h]
  have := congrArg conjTranspose this
  rw [conjTranspose_mul, conjTranspose_above, conjTranspose_above] at this
  rw [mulVec_mulVec, this]

omit [Fintype Φ] [DecidableEq Φ] in
open Classical in
theorem conjTranspose_marginalsBelow_mulVec (y : Ket (Finset E)) :
    (marginalsBelow O S t)ᴴ *ᵥ y = ∑ I with S I ∧ #I < t, y I • O.completions I := by
  ext φ
  rw [Finset.sum_apply, sum_filter]
  refine sum_congr rfl fun I _ => ?_
  by_cases hS : S I <;> by_cases ht : #I < t <;> by_cases hφ : O.Contains φ I <;> simp [marginalsBelow, completions, hS, ht, hφ]

theorem above_completions (hS : S I) (ht : #I < t) : above O S t *ᵥ O.completions I = 0 := by
  classical
  refine (kernelProjection_mulVec_eq_zero _).2 ⟨ket I, ?_⟩
  rw [conjTranspose_marginalsBelow_mulVec, sum_eq_single_of_mem I (by simp [hS, ht]) fun J _ h => by rw [ket_of_ne h, zero_smul],
    ket_self, one_smul]

theorem mem_degreeLE_of_above (h : above O S (t + 1) *ᵥ ψ = 0) : ψ ∈ O.degreeLE t := by
  obtain ⟨y, rfl⟩ := (kernelProjection_mulVec_eq_zero _).1 h
  rw [conjTranspose_marginalsBelow_mulVec]
  exact Submodule.sum_mem _ fun I hI => Submodule.smul_mem _ _ (completions_mem_degreeLE (by simp at hI; omega))

theorem above_of_mem_degreeLE (h : ψ ∈ O.degreeLE t) (hs : t < s) : above O (fun _ => True) s *ᵥ ψ = 0 :=
  funext fun _ => mulVec_eq_zero_of_mem_degreeLE h fun I hI => by rw [above_completions trivial (by omega)]; rfl

/-- Insisting on an entry at `z` raises the degree by at most 1. -/
theorem above_defined_of_mem_degreeLE [Fintype A] (z : Z) (h : ψ ∈ O.degreeLE t) (hs : t + 1 < s) :
    above O (O.Defined z) s *ᵥ ψ = 0 := by
  classical
  refine funext fun _ => mulVec_eq_zero_of_mem_degreeLE h fun I hI => ?_
  rw [← sum_completions_insert z I, mulVec_sum,
    sum_eq_zero fun a _ => above_completions defined_insert ((card_insert_le _ _).trans_lt (by omega))]
  rfl

theorem above_eq_zero_or_self (eigen : ∃ c : ℝ, above O S t *ᵥ ψ = c • ψ) : above O S t *ᵥ ψ = 0 ∨ above O S t *ᵥ ψ = ψ := by
  obtain ⟨c, hc⟩ := eigen
  rw [real_smul_eq] at hc
  by_cases h0 : (c : ℂ) = 0
  · exact .inl (by rw [hc, h0, zero_smul])
  · have := above_above_of_le (O := O) (S := S) (le_refl t) ψ
    rw [hc, mulVec_smul] at this
    exact .inr (funext fun φ => mul_left_cancel₀ h0 (congrFun this φ))

theorem exists_hasLevel (eigen : ∀ s, ∃ c : ℝ, above O S s *ᵥ ψ = c • ψ) (h : above O S (t + 1) *ᵥ ψ = 0) :
    ∃ s ≤ t, HasLevel O S s ψ := by
  induction t with
  | zero => exact ⟨0, le_rfl, above_eq_self.2 (by simp), h⟩
  | succ t ih =>
    obtain zero | self := above_eq_zero_or_self (eigen (t + 1))
    · obtain ⟨s, hs, level⟩ := ih zero
      exact ⟨s, by omega, level⟩
    · exact ⟨t + 1, le_rfl, self, h⟩

/-! ## The leading marginals -/

theorem leading_mulVec (ψ : Ket Φ) (I : Finset E) [Decidable (S I)] :
    (leading O S *ᵥ ψ) I = if S I then marginal O (above O S #I *ᵥ ψ) I else 0 := by
  split_ifs with h
  · rw [marginal, dotProduct_mulVec]; simp [leading, mulVec, h]
  · simp [leading, mulVec, h]

theorem HasLevel.leading_mulVec (h : HasLevel O S t ψ) (I : Finset E) [Decidable (S I)] :
    (leading O S *ᵥ ψ) I = if S I ∧ #I = t then marginal O ψ I else 0 := by
  rw [Kim.leading_mulVec]
  by_cases hS : S I
  swap
  · simp [hS]
  rcases lt_trichotomy #I t with ht | ht | ht
  · rw [← h.1, above_above_of_le ht.le, marginal_above ψ hS ht]; simp
  · simp [hS, ht, h.1]
  · rw [← above_above_of_ge (s := t + 1) ht, h.2]; simp [marginal, ht.ne']

theorem isIsometry_embed (separates : ∀ φ, ∃ I, S I ∧ ∀ φ', O.Contains φ' I ↔ φ' = φ) : IsIsometry (embed O S) := by
  classical
  refine isIsometry_polarPart fun ψ h => ?_
  have all (t : ℕ) : ∀ I, S I → #I < t → marginal O ψ I = 0 := by
    induction t with
    | zero => simp
    | succ t ih =>
      intro I hS ht
      have := congrFun h I
      rwa [leading_mulVec, ite_eq_left hS, above_eq_self.2 fun J hJ lt => ih J hJ (by omega)] at this
  ext φ
  obtain ⟨I, hS, hI⟩ := separates φ
  simpa [marginal, dotProduct, completions_apply, hI] using all _ I hS (Nat.lt_succ_self _)

theorem isDatabase_of_embed_ne_zero {φ : Φ} (h : embed O S I φ ≠ 0) : O.IsDatabase I := by
  classical
  by_contra hI
  obtain ⟨χ, e⟩ := polarPart_mulVec (leading O S) (ket φ)
  have := congrFun e I
  rw [leading_mulVec, marginal_of_not_isDatabase _ hI, ite_self, mulVec_ket] at this
  exact h this

variable [DecidableEq E]

theorem validAlong_leading [Fintype A] (z : Z) (ψ : Ket Φ) : ValidAlong (O.forget z) (leading O (fun _ => True) *ᵥ ψ) := by
  refine validAlong_forget.2 fun J hJ => ?_
  simp only [leading_mulVec, ite_true, card_insert_entry hJ]
  rw [sum_marginal_insert, marginal_above _ trivial (Nat.lt_succ_self _)]

/-- The embedding turns degree into size. -/
theorem embed_mul_above (t : ℕ) : embed O S * above O S t = proj (fun I : Finset E => t ≤ #I) * embed O S := by
  classical
  refine polarPart_mul_comm conjTranspose_above (conjTranspose_proj _) (ext_ket fun φ => funext fun I => ?_)
  rw [← mulVec_mulVec, ← mulVec_mulVec, proj_mulVec, leading_mulVec, leading_mulVec]
  by_cases hS : S I
  swap
  · simp [hS]
  by_cases ht : t ≤ #I
  · rw [above_above_of_ge ht, ite_eq_left ht]
  · rw [above_above_of_le (by omega), marginal_above _ hS (by omega), ite_eq_right ht, ite_self]

theorem card_lt_of_embed_ne_zero (h : above O S t *ᵥ ψ = 0) (hI : (embed O S *ᵥ ψ) I ≠ 0) : #I < t := by
  by_contra ht
  have := congrFun (congrArg (· *ᵥ ψ) (embed_mul_above (O := O) (S := S) t)) I
  simp only [← mulVec_mulVec, h, mulVec_zero] at this
  rw [proj_mulVec, ite_eq_left (by omega)] at this
  exact hI this.symm

theorem embed_uniformKet [Nonempty Φ] : embed O (fun _ => True) *ᵥ uniformKet Φ = ket ∅ := by
  have level : HasLevel O (fun _ => True) 0 (uniformKet Φ) :=
    ⟨above_eq_self.2 (by simp), above_of_mem_degreeLE (uniformKet_mem_degreeLE 0) Nat.one_pos⟩
  have image : leading O (fun _ => True) *ᵥ uniformKet Φ =
      ((Fintype.card Φ * (√(Fintype.card Φ : ℝ))⁻¹ : ℝ) : ℂ) • ket (∅ : Finset E) := by
    ext I
    rw [level.leading_mulVec]
    by_cases h : I = ∅ <;> simp [h, ket_apply, marginal, dotProduct, uniformKet]
  have row (φ : Φ) : leading O (fun _ => True) ∅ φ = 1 := by
    have := leading_mulVec (O := O) (S := fun _ => True) (ket φ) ∅
    rw [above_eq_self.2 (by simp)] at this
    simpa [marginal, dotProduct, ket_apply] using this
  have eigen : ((leading O fun _ => True)ᴴ * leading O fun _ => True) *ᵥ uniformKet Φ = (Fintype.card Φ : ℝ) • uniformKet Φ := by
    rw [← mulVec_mulVec, image, mulVec_smul, mulVec_ket]
    ext φ
    simp [row, uniformKet]
  have pos : (0 : ℝ) < Fintype.card Φ := Nat.cast_pos.2 Fintype.card_pos
  rw [embed, polarPart_mulVec_of_eigenvector eigen, image, real_smul_eq, smul_smul, ← Complex.ofReal_mul, mul_left_comm, ← mul_inv,
    Real.mul_self_sqrt pos.le, mul_inv_cancel₀ pos.ne', Complex.ofReal_one, one_smul]

/-! ## Reading the answer at a query point -/

omit [Fintype Φ] [DecidableEq Φ] [Fintype E] [DecidableEq E] in
theorem answer_eq_iff_mem {φ : Φ} {z : Z} {a : A} (hz : O.Defined z I) (h : O.completions I φ ≠ 0) :
    O.answer φ z = a ↔ O.entry z a ∈ I := by
  have hφ : O.Contains φ I := by_contra fun hφ => h (ite_eq_right hφ)
  obtain ⟨b, hb⟩ := hz
  exact ⟨fun e => by rwa [← e, hφ.answer_eq hb], hφ.answer_eq⟩

theorem above_mul_answer (z : Z) (a : A) (t : ℕ) :
    above O (O.Defined z) t * proj (O.answer · z = a) = proj (O.answer · z = a) * above O (O.Defined z) t := by
  refine kernelProjection_mul_comm (conjTranspose_proj _) (conjTranspose_proj fun I : Finset E => O.entry z a ∈ I)
    (mul_proj_eq_proj_mul.2 fun I φ h => ?_)
  have hI : O.Defined z I ∧ #I < t := by_contra fun hI => h (ite_eq_right hI)
  exact answer_eq_iff_mem hI.1 fun e => h ((ite_eq_left hI).trans e)

theorem leading_mul_answer (z : Z) (a : A) : leading O (O.Defined z) * proj (O.answer · z = a) =
    proj (fun I : Finset E => O.entry z a ∈ I) * leading O (O.Defined z) := by
  refine mul_proj_eq_proj_mul.2 fun I φ h => ?_
  have hz : O.Defined z I := by_contra fun hz => h (ite_eq_right hz)
  obtain ⟨φ', -, h'⟩ := exists_ne_zero_of_sum_ne_zero
    (show ∑ φ', O.completions I φ' * above O (O.Defined z) #I φ' φ ≠ 0 from fun e => h ((ite_eq_left hz).trans e))
  exact (mul_proj_eq_proj_mul.1 (above_mul_answer z a #I) φ' φ (right_ne_zero_of_mul h')).trans
    (answer_eq_iff_mem hz (left_ne_zero_of_mul h'))

/-! ## The embedding -/

omit [Fintype Φ] [DecidableEq Φ] [DecidableEq E] in
theorem exists_table (hO : O.answer.Injective) (φ : Φ) : ∃ I, (∀ z, O.Defined z I) ∧ ∀ φ', O.Contains φ' I ↔ φ' = φ := by
  classical
  have mem (z) : O.entry z (O.answer φ z) ∈ univ.filter (O.Has φ) := by simp [O.has_entry]
  exact ⟨_, fun z => ⟨_, mem z⟩, fun φ' =>
    ⟨fun h => hO (funext fun z => h.answer_eq (mem z)), fun h e he => h ▸ (mem_filter.1 he).2⟩⟩

/-- The embedding of any oracle that is determined by its answers. -/
def embedding [Nonempty Φ] [Fintype A] (hO : O.answer.Injective) : O.Embedding where
  W := embed O fun _ => True
  Wz z := embed O (O.Defined z)
  isIsometry := isIsometry_embed fun φ => (exists_table hO φ).imp fun _ h => ⟨trivial, h.2⟩
  isIsometry_at z := isIsometry_embed fun φ => (exists_table hO φ).imp fun _ h => ⟨h.1 z, h.2⟩
  isDatabase _ _ := isDatabase_of_embed_ne_zero
  isDatabase_at _ _ _ := isDatabase_of_embed_ne_zero
  uniform := embed_uniformKet
  size t _ hψ _ h := Nat.le_of_lt_succ (card_lt_of_embed_ne_zero (above_of_mem_degreeLE hψ t.lt_succ_self) h)
  size_at z t _ hψ _ h := Nat.le_of_lt_succ (card_lt_of_embed_ne_zero (above_defined_of_mem_degreeLE z hψ (Nat.lt_succ_self _)) h)
  degree I := mem_degreeLE_of_above (S := fun _ => True) (by
    have : proj (fun J : Finset E => #I + 1 ≤ #J) *ᵥ ket I = 0 := by
      ext J; rw [proj_mulVec]; by_cases h : J = I <;> simp [ket_apply, h]
    rw [mulVec_mulVec, ← conjTranspose_above, ← conjTranspose_mul, embed_mul_above, conjTranspose_mul, conjTranspose_proj,
      ← mulVec_mulVec, this, mulVec_zero])
  valid z ψ := by
    obtain ⟨χ, e⟩ := polarPart_mulVec (leading O fun _ => True) ψ
    rw [embed, e]
    exact validAlong_leading z χ
  read z I φ h := (mul_proj_eq_proj_mul.1
    (polarPart_mul_comm (conjTranspose_proj _) (conjTranspose_proj _) (leading_mul_answer z (O.answer φ z))) I φ h).1 rfl

end Shared.Quantum.Kim
