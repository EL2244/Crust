import DegreeFalls.Regularity.Hilbert

/-!
# Rearranging regular lists

Consequences of the rules of Section 5.1 that Section 10 uses without comment.
-/

namespace DegreeFalls.SecondExample
open Finset Λ

variable {k V G ι ι' : Type} [Field k] [AddCommMonoid G] {w : V → G} {δ : ι → G} {δ' : ι' → G} {T : Set G}
  {I I' : Ideal (Λ k V)} {f f' : ι → Λ k V} {g : ι' → Λ k V} {S : Finset ι} {S' : Finset ι'}

theorem idealOf_coe (f : ι → Λ k V) (S : Finset ι) : idealOf (fun i : S => f i) univ = idealOf f S :=
  congrArg Ideal.span (by ext; simp)

theorem var_mul_var_mem {v v' : V} {d : G} (h : w v + w v' = d) : var v * var v' ∈ forms k w d :=
  h ▸ mul_mem_forms (var_mem_forms w v) (var_mem_forms w v')

theorem eq_zero_of_mem_piece {u : Λ k V} (hu : u ∈ piece k w T) (empty : ∀ d, d ∉ T) : u = 0 :=
  Λ.ext fun s => (mem_supported.1 hu s (empty _)).trans (map_zero _).symm

/-- If the degrees leave no room for a product of two forms, then a regular list has no syzygies at all. -/
theorem mem_of_no_room [DecidableEq G] (h : Graded w δ I f) (reg : Regular w δ T I f S)
    (no_room : ∀ d i j, d + δ j + δ i ∉ T) {u : ι → Λ k V} (hu : ∀ i ∈ S, u i ∈ piece k w (shift T (δ i)))
    (syzygy : ∑ i ∈ S, u i * f i ∈ I) : ∀ i ∈ S, u i ∈ I := by
  obtain ⟨U, -, deg, hU⟩ := (reg u hu syzygy).exists_matrix h hu
  have zero (i j : ι) : U i j = 0 := eq_zero_of_mem_piece (deg i j) fun d => no_room d i j
  simpa [zero] using hU

theorem timesΦ_comm (H : Set G → ℕ) : timesΦ δ S (timesΦ δ' S' H) T = timesΦ δ' S' (timesΦ δ S H) T :=
  sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => congrArg H (shift_comm _ _ _))

/-- If `H ≤ H'` in the lower degrees, then after multiplying by `[Φ]` the excess of `H` over `H'` is no larger. -/
theorem timesΦ_add_le {H H' : Set G → ℕ}
    (le : ∀ R ⊆ S, R.Nonempty → H (shift T (∑ i ∈ R, δ i)) ≤ H' (shift T (∑ i ∈ R, δ i))) :
    timesΦ δ S H T + H' T ≤ timesΦ δ S H' T + H T := by
  classical
  have := sum_le_sum fun R (hR : R ∈ S.powerset.erase ∅) =>
    le R (mem_powerset.1 (mem_of_mem_erase hR)) (nonempty_iff_ne_empty.2 (ne_of_mem_erase hR))
  simp only [timesΦ, ← sum_erase_add S.powerset _ (empty_mem_powerset S), sum_empty, shift_zero]
  omega

variable [PartialOrder G] [CanonicallyOrderedAdd G]

theorem shift_anti (hT : IsLowerSet T) : Antitone (shift T) := fun _ _ le _ => hT (add_le_add le_rfl le)

variable [DecidableEq G]

/-- Regularity sees only the part of the ideal in the given degrees. -/
theorem regular_of_agree (h : Graded w δ I f) (hT : IsLowerSet T) (reg : Regular w δ T I f S)
    (agree : ∀ u ∈ piece k w T, u ∈ I ↔ u ∈ I') : Regular w δ T I' f S := by
  intro u hu syzygy
  have products : ∑ i ∈ S, u i * f i ∈ piece k w T := sum_mem fun i hi => mul_mem_piece (hu i hi) (h.form i)
  obtain ⟨U, symm, deg, hU⟩ := (reg u hu ((agree _ products).2 syzygy)).exists_matrix h hu
  refine ⟨U, symm, fun i hi => (agree _ (piece_mono (hT.shift_subset (δ i)) ?_)).1 (hU i hi)⟩
  exact sub_mem (hu i hi) (sum_mem fun j _ => mul_mem_piece (deg i j) (h.form j))

/-- Two rings that have the same monomials in the given degrees have the same regular lists. -/
theorem regular_of_same_monomials {Δ Δ' : Set (Finset V)} (h : Graded w δ I f) (hT : IsLowerSet T)
    (reg : Regular w δ T (outside k Δ) f S) (hΔ : IsLowerSet Δ) (hΔ' : IsLowerSet Δ')
    (same : ∀ s, degree w s ∈ T → (s ∈ Δ ↔ s ∈ Δ')) : Regular w δ T (outside k Δ') f S := by
  refine regular_of_agree ⟨isHomogeneous_outside w Δ, h.form, h.ne_zero⟩ hT reg fun u hu => ?_
  rw [mem_outside hΔ, mem_outside hΔ']
  refine forall_congr' fun s => ?_
  by_cases hs : degree w s ∈ T
  · rw [same s hs]
  · simp [mem_supported.1 hu s hs]

variable [CharP k 2]

/-- A list whose members occur at distinct places of a regular list is regular. -/
theorem regular_of_sublist (h : Graded w δ I f) (hT : IsLowerSet T) (reg : Regular w δ T I f S) (φ : S' → ι)
    (injective : Function.Injective φ) (occurs : ∀ i : S', φ i ∈ S ∧ δ (φ i) = δ' i ∧ f (φ i) = g i) :
    Regular w δ' T I g S' := by
  classical
  rcases S'.eq_empty_or_nonempty with rfl | ⟨i₀, h₀⟩
  · exact regular_empty
  let ψ (i : ι') : ι := if hi : i ∈ S' then φ ⟨i, hi⟩ else φ ⟨i₀, h₀⟩
  have hψ {i : ι'} (hi : i ∈ S') : ψ i = φ ⟨i, hi⟩ := dite_eq_left hi
  have sublist := reg.comp h hT ψ (S' := S') (fun i hi => hψ hi ▸ (occurs _).1)
    fun i hi j hj e => congrArg Subtype.val (injective ((hψ hi).symm.trans (e.trans (hψ hj))))
  refine (sublist.congr fun i hi => ?_).regrade fun i hi s _ hs => ?_
  · simp [hψ hi, (occurs _).2.2]
  · rwa [hψ hi, (occurs _).2.1]

/-- If `(f', g)` is regular and `f` agrees with `f'` modulo `g`, then `(f, g)` is regular. -/
theorem regular_exchange [Fintype V] (hf : Graded w δ I f) (hf' : Graded w δ I f') (hg : Graded w δ' I g)
    (hT : IsLowerSet T) (first : Regular w δ T I f' S) (second : Regular w δ' T (I ⊔ idealOf f' S) g S')
    (agree : ∀ i ∈ S, f i - f' i ∈ idealOf g S') : Regular w δ T I f S ∧ Regular w δ' T (I ⊔ idealOf f S) g S' := by
  have hg₁ : Graded w δ' (I ⊔ idealOf f S) g := ⟨(hf.sup_idealOf S).ideal, hg.form, hg.ne_zero⟩
  have hg₂ : Graded w δ' (I ⊔ idealOf f' S) g := ⟨(hf'.sup_idealOf S).ideal, hg.form, hg.ne_zero⟩
  have ideals : I ⊔ idealOf f' S ⊔ idealOf g S' ≤ I ⊔ idealOf f S ⊔ idealOf g S' := by
    refine sup_le (sup_le (le_sup_left.trans le_sup_left) (idealOf_le.2 fun i hi => ?_)) le_sup_right
    rw [← sub_sub_cancel (f i) (f' i)]
    exact sub_mem (Ideal.mem_sup_left (Ideal.mem_sup_right (mem_idealOf hi))) (Ideal.mem_sup_right (agree i hi))
  -- The quotient by `(f, g)` is as small as it can be, so both of the general inequalities are equalities.
  have total : timesΦ δ S (timesΦ δ' S' (hilbert w (I ⊔ idealOf f S ⊔ idealOf g S'))) T ≤ hilbert w I T := by
    rw [first.hilbert_eq hf' hT Set.Subset.rfl]
    refine timesΦ_le_timesΦ hT Set.Subset.rfl fun T' sub => ?_
    rw [second.hilbert_eq hg₂ hT sub]
    exact sum_le_sum fun _ _ => hilbert_anti ideals
  have each (R) (_ : R ∈ S.powerset) := hilbert_le_timesΦ hg₁ S' (shift T (∑ i ∈ R, δ i))
  refine ⟨.of_hilbert hf hT ((sum_le_sum each).trans total), .of_hilbert hg₁ hT ?_⟩
  have := (sum_eq_sum_iff_of_le each).1 ((sum_le_sum each).antisymm (total.trans (hilbert_le_timesΦ hf S T))) ∅
    (empty_mem_powerset S)
  rw [sum_empty, shift_zero] at this
  exact this.ge

end DegreeFalls.SecondExample
