import DegreeFalls.Falls.Boolean
import DegreeFalls.Guessing.Cost
import DegreeFalls.Guessing.Equations
import Shared.Probability.Basic

/-!
# The definitions for MinRank mean what they should

The equations express the problem, the things that an attacker wants are degree falls, the model contains the usual
attacks, the bound on the cost admits large matrices, some instances do have cheap falls, and the range of Theorem 9.3
is not empty. The multigraded notion of a fall includes the usual one.
-/

namespace DegreeFalls.MinRank
open Finset Matrix

variable {M K r κ : ℕ}

/-- **The Kipnis–Shamir equations express MinRank.** With all `M - r` kernel vectors, a solution gives rank at most
`r`. -/
theorem rank_le_of_solution (T₀ : Matrix (Fin (r + κ)) (Fin (r + κ)) 𝔽₂)
    (T : Fin K → Matrix (Fin (r + κ)) (Fin (r + κ)) 𝔽₂) {z : Unknown K r κ → 𝔽₂}
    (solution : ∀ j i, kipnisShamir r κ T₀ T j i z = 0) : (T₀ + ∑ l, z (.inl l) • T l).rank ≤ r := by
  let Y : Matrix (Fin (r + κ)) (Fin κ) 𝔽₂ := .of fun c j => kernelVector z j c
  have zero : (T₀ + ∑ l, z (.inl l) • T l) * Y = 0 := Matrix.ext fun i j => solution j i
  have one : Y.submatrix (Fin.natAdd r) id = 1 :=
    Matrix.ext fun c j => by simp [Y, kernelVector, Matrix.one_apply, Fin.ext_iff]
  have sylvester := rank_add_rank_le_card_of_mul_eq_zero zero
  have full := Y.rank_submatrix_le (Fin.natAdd r) id
  rw [Fintype.card_fin] at sylvester
  rw [one, rank_one, Fintype.card_fin] at full
  omega

/-- **The left kernel follows by transposition,** since the transposed matrices are uniform too. -/
theorem pr_transpose (E : (Fin K → Matrix (Fin M) (Fin M) 𝔽₂) → Prop) :
    (unif (Fin K → Matrix (Fin M) (Fin M) 𝔽₂)).pr (fun T => E fun l => (T l)ᵀ) = (unif _).pr E :=
  pr_unif_equiv (Equiv.piCongrRight fun _ => (transposeAddEquiv (Fin M) (Fin M) 𝔽₂).toEquiv) E

/-- **Other bases are covered, if they are fixed in advance.** The matrices are still uniform after a change `A` of the
basis for `x` and a change `B` of the basis for the kernel vectors. -/
theorem pr_change_bases (A : GL (Fin K) 𝔽₂) (B : GL (Fin M) 𝔽₂) (E : (Fin K → Matrix (Fin M) (Fin M) 𝔽₂) → Prop) :
    (unif (Fin K → Matrix (Fin M) (Fin M) 𝔽₂)).pr (fun T => E fun l => (∑ i, A.val i l • T i) * B.val)
      = (unif _).pr E := by
  let change (A : GL (Fin K) 𝔽₂) (B : GL (Fin M) 𝔽₂) (T : Fin K → Matrix (Fin M) (Fin M) 𝔽₂) (l : Fin K) :=
    (∑ i, A.val i l • T i) * B.val
  have undo (T) : change A B (change A⁻¹ B⁻¹ T) = T := funext fun l => by
    simp only [change, ← smul_mul_assoc, ← sum_mul, mul_assoc, Units.inv_mul, mul_one, smul_sum, smul_smul]
    rw [sum_comm]
    simp only [← sum_smul, mul_comm (A.val _ l), ← Matrix.mul_apply, Units.inv_mul]
    simp [Matrix.one_apply]
  exact pr_unif_comp (law_bijective (Finite.surjective_iff_bijective.1 fun T => ⟨_, undo T⟩)) E

/-- **What an attacker wants is a degree fall.** Every nonzero polynomial in `x` alone or in the `yʲ` alone is one. That
includes `1`, which rejects a guess, and a polynomial that gives the value of an unknown. -/
theorem isDegreeFall_of_one_side (τ : Subcube K r κ) (g : Fin κ → Fin M → BoolPoly (Unknown K r κ))
    {P : BoolPoly (Unknown K r κ)} (nonzero : P ≠ 0) (alone : ∀ s ∈ P.monomials, s.toLeft = ∅ ∨ s.toRight = ∅) :
    τ.IsDegreeFall g P := by
  refine fun mem => nonzero ((Submodule.span_le (p := ⊥)).2 ?_ mem)
  rintro _ ⟨u, j, i, -, ⟨_, ⟨s, hs, rfl⟩, le⟩, -⟩
  have both := toBidegree_mono le
  rw [map_add, multidegree.eq_1 (s \ _), ← degree, toBidegree_degree, degree_bidegree] at both
  have left : #(s \ τ.fixed).toLeft ≤ #s.toLeft := card_le_card (toLeft_subset_toLeft sdiff_subset)
  have right : #(s \ τ.fixed).toRight ≤ #s.toRight := card_le_card (toRight_subset_toRight sdiff_subset)
  have one : toBidegree ((1, Pi.single j 1) : Multidegree κ) = (1, 1) := by simp [toBidegree_apply]
  have alone := alone s hs
  simp only [one, ← card_eq_zero, Prod.le_def, Prod.fst_add, Prod.snd_add] at alone both
  omega

/-- **Guessing a kernel vector is an attack in the model.** Fix all `r` coordinates of one vector, at the cost `2 ^ r`.
The equations that remain are rows of the matrix, and each of them is a degree fall unless it is zero. -/
theorem kernel_attack (T₀ : Matrix (Fin M) (Fin M) 𝔽₂) (T : Fin K → Matrix (Fin M) (Fin M) 𝔽₂)
    (y : Unknown K r 1 → 𝔽₂) (i : Fin M) :
    let g := kipnisShamir r 1 T₀ T
    let τ : Subcube K r 1 := ⟨univ.map .inr, y⟩
    τ.cost (Set.Iic (1, 1)) = 2 ^ r ∧ τ.restrict (g 0 i) ∈ τ.Mac g (Set.Iic (1, 1)) ∧
      (τ.restrict (g 0 i) ≠ 0 → τ.IsDegreeFall g (τ.restrict (g 0 i))) := by
  intro g τ
  have right {s : Finset (Unknown K r 1)} (free : Disjoint s τ.fixed) : s.toRight = ∅ :=
    eq_empty_of_forall_notMem fun v hv => disjoint_left.1 free (mem_toRight.1 hv) (by simp [τ])
  refine ⟨?_, Submodule.subset_span ⟨∅, 0, i, by simp, ?_, (one_mul _).symm⟩, fun nonzero => ?_⟩
  · rw [Subcube.cost, ite_eq_left, one_pow, mul_one]
    · simp [τ]
    rintro s ⟨free, low⟩
    rw [← card_toLeft_add_card_toRight, right free]
    exact (congrArg Prod.fst ((toBidegree_degree s).trans (degree_bidegree s))).ge.trans low.1
  · simp [multidegree, Prod.le_def, Pi.le_def]
  · refine isDegreeFall_of_one_side τ g nonzero (BoolPoly.mem_supported_iff_monomials.1
      (Subcube.restrict_mem_supported (A := Set.univ) ?_ fun s _ => .inr (right sdiff_disjoint)))
    exact BoolPoly.mem_supported_iff_monomials.2 fun _ _ => trivial

/-- So the exponent `θ` cannot exceed `r`, whatever the matrices `T`. -/
theorem not_noCheapFall_rank (fits : r < M) (T : Fin K → Matrix (Fin M) (Fin M) 𝔽₂) : ¬ NoCheapFall r (r + 1) T := by
  obtain ⟨cost, row, fall⟩ := kernel_attack (r := r) 1 T 0 ⟨r, fits⟩
  refine fun none => (none 1 1 fits _ _ (isLowerSet_Iic _) (cost.trans_lt (by simp [pow_succ])) _ row).1
    (fall fun zero => ?_)
  simpa [Subcube.restrict, kipnisShamir, kernelVector] using congrFun zero 0

private theorem cost_le (K r a b : ℕ) :
    (Subcube.mk ∅ 0 : Subcube K r 1).cost (Set.Iic (a, fun _ => b)) ≤ (monomialsUpTo K a * monomialsUpTo r b) ^ 2 := by
  rw [Subcube.cost, card_empty, pow_zero, one_mul]
  refine Nat.pow_le_pow_left ?_ 2
  split_ifs
  · exact Nat.mul_pos (monomialsUpTo_pos _ _) (monomialsUpTo_pos _ _)
  have count := card_filter_bidegree (α := Fin K) (β := Fin 1 × Fin r) a b
  simp only [Fintype.card_prod, Fintype.card_fin, one_mul] at count
  rw [← count, ← Set.ncard_coe_finset]
  refine le_of_eq (congrArg _ (Set.ext fun s => ?_))
  have degrees : ((multidegree s).1, ∑ j, (multidegree s).2 j) = (#s.toLeft, #s.toRight) :=
    (toBidegree_degree s).trans (degree_bidegree s)
  simp only [Prod.mk.injEq, Fin.sum_univ_one] at degrees
  simp [Subcube.columns, Prod.le_def, Pi.le_def, degrees]

/-- **The bound on the cost admits large matrices,** such as the one of bidegree `(4, 12)` for one kernel vector. -/
theorem cost_example : (Subcube.mk ∅ 0 : Subcube 1176 284 1).cost (Set.Iic (4, fun _ => 12)) < 2 ^ 214 := by
  refine (cost_le 1176 284 4 12).trans_lt ?_
  rw [monomialsUpTo_eq_sum_div, monomialsUpTo_eq_sum_div]
  decide +kernel

private theorem isDegreeFall_one (τ : Subcube K r κ) (g : Fin κ → Fin M → BoolPoly (Unknown K r κ)) :
    τ.IsDegreeFall g 1 :=
  isDegreeFall_of_one_side τ g one_ne_zero <| BoolPoly.mem_supported_iff_monomials.1 <|
    BoolPoly.monomial_mem_supported (s := ∅) (A := {s | s.toLeft = ∅ ∨ s.toRight = ∅}) (.inl rfl)

/-- **Some instances do have a cheap fall.** If the matrices `T` are zero and `T₀ = 1`, one equation reads `1 = 0`. -/
theorem not_noCheapFall_zero : ¬ NoCheapFall 284 214 (0 : Fin 1176 → Matrix (Fin 9764) (Fin 9764) 𝔽₂) := by
  refine fun none => (none 1 1 (by norm_num) _ _ (isLowerSet_Iic _) cost_example 1 ?_).1 (isDegreeFall_one _ _)
  exact Submodule.subset_span
    ⟨∅, 0, ⟨284, by norm_num⟩, by simp, Set.mem_Iic.2 (by simp [multidegree, Prod.le_def, Pi.le_def]),
      funext fun z => by simp [BoolPoly.monomial, Subcube.restrict, kipnisShamir, kernelVector]⟩

/-- The same instances have a fall in total degree `2`. -/
theorem not_noLowFall_zero {w : ℕ} {D : ℝ} (hD : 2 ≤ D) (fits : r < M) :
    ¬ NoLowFall r w D (0 : Fin K → Matrix (Fin M) (Fin M) 𝔽₂) := by
  refine fun none => none 1 1 fits ⟨∅, 0⟩ (by simp) 1 ?_ (isDegreeFall_one _ _)
  exact Submodule.subset_span ⟨∅, 0, ⟨r, fits⟩, by simp, by simpa [multidegree, one_add_one_eq_two] using hD,
    funext fun z => by simp [BoolPoly.monomial, Subcube.restrict, kipnisShamir, kernelVector]⟩

private theorem monomialsUpTo_le_pow (n t : ℕ) : monomialsUpTo n t ≤ (n + 1) ^ t := by
  induction t with
  | zero => simp [monomialsUpTo]
  | succ t ih =>
    rw [monomialsUpTo, sum_range_succ, ← monomialsUpTo, pow_succ, mul_add_one, add_comm]
    refine Nat.add_le_add ((Nat.choose_le_pow _ _).trans ?_) ih
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left n.le_succ t)

/-- **The range of Theorem 9.3 is not empty,** whatever the constant `C`. Neither `θ` nor the degree is bounded in it,
and the bound on the cost admits the matrix of any bidegree `(t, t)`. Take `M = c³` and `K = r = c²`. -/
theorem exists_in_range (C t : ℕ) : ∃ M K r : ℕ, 0 < M ∧ C * K ≤ M ∧ C * M ≤ K * r ∧ K * r ^ 2 ≤ M ^ 2 ∧
    let θ := ⌊2 * K * r / (3 * M : ℝ) * Real.logb 2 (M / (max K r : ℕ))⌋₊
    t ≤ θ ∧ (t : ℝ) ≤ K * r / (3 * M) ∧ (Subcube.mk ∅ 0 : Subcube K r 1).cost (Set.Iic (t, fun _ => t)) < 2 ^ θ := by
  obtain ⟨k, hC, ht⟩ : ∃ k, C ≤ k ∧ 18 * t + 2 ≤ k := ⟨C + 18 * t + 2, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 2 ^ k := ⟨_, rfl⟩
  have large : k < c := hc ▸ Nat.lt_two_pow_self
  have natural : 0 < c := by omega
  have c_pos : (0 : ℝ) < c := Nat.cast_pos.2 natural
  have exponent : 12 * t * k + 1 ≤ ⌊2 * (c ^ 2 : ℕ) * (c ^ 2 : ℕ) / (3 * (c ^ 3 : ℕ) : ℝ) *
      Real.logb 2 ((c ^ 3 : ℕ) / (max (c ^ 2) (c ^ 2) : ℕ))⌋₊ := by
    have log : Real.logb 2 c = k := by simp [hc, Real.logb_pow]
    have room : ((36 * t * k + 3 : ℕ) : ℝ) ≤ (2 * c * k : ℕ) := Nat.cast_le.2 (by nlinarith)
    rw [Nat.le_floor_iff' (by omega), max_self]
    push_cast at room ⊢
    rw [show (c : ℝ) ^ 3 / c ^ 2 = c by field_simp,
      show 2 * (c : ℝ) ^ 2 * c ^ 2 / (3 * c ^ 3) = 2 * c / 3 by field_simp, log]
    linarith
  refine ⟨c ^ 3, c ^ 2, c ^ 2, by positivity, ?_, ?_, le_of_eq (by ring), le_trans (by nlinarith) exponent, ?_, ?_⟩
  · exact (Nat.mul_le_mul_right _ (by omega : C ≤ c)).trans_eq (by ring)
  · exact (Nat.mul_le_mul_right _ (by omega : C ≤ c)).trans_eq (by ring)
  · push_cast
    rw [show (c : ℝ) ^ 2 * c ^ 2 / (3 * c ^ 3) = c / 3 by field_simp, le_div_iff₀ three_pos]
    exact_mod_cast (by omega : t * 3 ≤ c)
  · have few : monomialsUpTo (c ^ 2) t ≤ (c ^ 3) ^ t :=
      (monomialsUpTo_le_pow _ t).trans (Nat.pow_le_pow_left (by nlinarith [pow_pos natural 2]) t)
    calc _ ≤ ((c ^ 3) ^ t * (c ^ 3) ^ t) ^ 2 := (cost_le ..).trans (Nat.pow_le_pow_left (Nat.mul_le_mul few few) 2)
      _ = 2 ^ (12 * t * k) := by rw [hc]; ring
      _ < _ := Nat.pow_lt_pow_right one_lt_two exponent

private theorem total_multidegree (s : Finset (Unknown K r κ)) : (multidegree s).1 + ∑ j, (multidegree s).2 j = #s :=
  (congrArg (fun d : ℕ × ℕ => d.1 + d.2) ((toBidegree_degree s).trans (degree_bidegree s))).trans
    card_toLeft_add_card_toRight

/-- Without a guess, the matrix for the multidegrees of total degree at most `D` is the Macaulay matrix of Section 1. -/
theorem mac_total (g : Fin κ → Fin M → BoolPoly (Unknown K r κ)) (D : ℕ) :
    (Subcube.mk ∅ 0).Mac g {d | d.1 + ∑ j, d.2 j ≤ D} = Mac (Function.uncurry g) D := by
  have total (s : Finset (Unknown K r κ)) (j : Fin κ) :
      (multidegree s).1 + 1 + ∑ i, ((multidegree s).2 i + (Pi.single j 1 : Fin κ → ℕ) i) = #s + 2 := by
    rw [sum_add_distrib, add_add_add_comm, total_multidegree]
    simp
  have same (P : BoolPoly (Unknown K r κ)) : (Subcube.mk ∅ 0 : Subcube K r κ).restrict P = P :=
    funext fun z => congrArg P (funext fun v => ite_eq_right (notMem_empty v))
  rw [Subcube.Mac, Mac]
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_mono ?_)
  · rintro P ⟨s, j, i, -, le, row⟩
    exact ⟨s, (j, i), (total s j).ge.trans le, by rwa [same] at row⟩
  · rintro P ⟨s, ⟨j, i⟩, le, row⟩
    exact ⟨s, j, i, disjoint_empty_right s, (total s j).le.trans le, by rwa [same]⟩

/-- **The two notions of degree fall fit together.** Theorem 9.3 excludes falls in the sense of Section 1. -/
theorem NoLowFall.not_hasDegreeFall {w : ℕ} {D : ℝ} {T : Fin K → Matrix (Fin M) (Fin M) 𝔽₂} (none : NoLowFall r w D T)
    (nonneg : 0 ≤ D) (T₀ : Matrix (Fin M) (Fin M) 𝔽₂) (fits : r + κ ≤ M) :
    ¬ HasDegreeFall (Function.uncurry (kipnisShamir r κ T₀ T)) ⌊D⌋₊ := by
  rintro ⟨P, mem, d, low, new⟩
  rw [← mac_total] at mem new
  rw [BoolPoly.hasDegreeLE_iff, BoolPoly.mem_supported_iff_monomials] at low
  refine none T₀ κ fits ⟨∅, 0⟩ (by simp) P (by simpa only [Nat.le_floor_iff nonneg] using mem)
    fun own => new (Submodule.span_mono ?_ own)
  rintro _ ⟨u, j, i, free, ⟨_, ⟨s, hs, rfl⟩, le⟩, rfl⟩
  refine ⟨u, j, i, free, (add_le_add le.1 (sum_le_sum fun j _ => le.2 j)).trans ?_, rfl⟩
  simpa [total_multidegree] using low s hs

/-- **Crossbred in its usual form is covered.** It looks in a large matrix for polynomials that are linear in the
unknowns which the later guesses leave free. Below the cost `2 ^ θ`, every such polynomial is zero after the guess. -/
theorem NoCheapFall.restrict_eq_zero {θ : ℕ} {T : Fin K → Matrix (Fin M) (Fin M) 𝔽₂} (none : NoCheapFall r θ T)
    (T₀ : Matrix (Fin M) (Fin M) 𝔽₂) (fits : r + κ ≤ M) {τ σ : Subcube K r κ} {𝒟 : Set (Multidegree κ)}
    (lower : IsLowerSet 𝒟) (cheap : τ.cost 𝒟 < 2 ^ θ) (later : σ.points ⊆ τ.points) (few : #σ.fixed < θ)
    {P : BoolPoly (Unknown K r κ)} (mem : P ∈ τ.Mac (kipnisShamir r κ T₀ T) 𝒟)
    (linear : ∀ s ∈ P.monomials, #(s \ σ.fixed) ≤ 1) : σ.restrict P = 0 := by
  have mono {d e : Multidegree κ} (le : d ≤ e) : d.1 + ∑ j, d.2 j ≤ e.1 + ∑ j, e.2 j :=
    add_le_add le.1 (sum_le_sum fun j _ => le.2 j)
  refine (Submodule.span_le (p := ⊥)).2 ?_ ((none T₀ κ fits τ 𝒟 lower cheap P mem).2 σ {d | d.1 + ∑ j, d.2 j ≤ 1}
    later (fun _ _ le => (mono le).trans) ?_ ?_)
  · rintro _ ⟨s, j, i, -, le, -⟩
    simp [sum_add_distrib] at le
    omega
  · rw [Subcube.cost, ite_eq_left fun s hs => (total_multidegree s).ge.trans hs.2, one_pow, mul_one]
    exact Nat.pow_lt_pow_right one_lt_two few
  · rintro _ ⟨_, ⟨s, hs, rfl⟩, le⟩
    exact (mono le).trans ((total_multidegree _).le.trans (linear s hs))

end DegreeFalls.MinRank
