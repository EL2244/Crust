import DegreeFalls.MinRank.Bidegree
import DegreeFalls.Regularity.Counting
import DegreeFalls.Regularity.Minors
import DegreeFalls.SecondExample.Condition
import DegreeFalls.SecondExample.Sorted
import DegreeFalls.SecondExample.Truncated

/-!
# The minors that guarantee `Reg`

By (Rank), a list inherits the property `Reg(k, a; l, b)` from an example if its quotients are no larger. In each ring
`Λ_{s,t}` and each multidegree, one minor guarantees this. Few minors are needed, because the copies can be sorted by
their degrees, and in each multidegree only `k + 1` values of `s` and `l + 1` values of `t` matter. This gives the
factor `R` of Proposition 10.3.
-/

namespace DegreeFalls.SecondExample
noncomputable section
open Finset Λ MinRank

variable {F ι : Type} [Field F] {K r κ k a l b : ℕ} (X X' : Finset (Fin K)) (Y Y' : Finset (Fin r))
  (f : ι → Fin K × Fin r → F)

theorem multigraded_copies (Δ : Set (Finset (Unknown K r κ))) :
    Graded Unknown.degree (fun p => (1, Pi.single p.1 1)) (outside F Δ) (copies κ f) where
  ideal := isHomogeneous_outside _ _
  form _ := sum_mem fun _ _ => Submodule.smul_mem _ _ (var_mul_var_mem (by simp [Unknown.degree]))
  ne_zero := by simp

variable [Fintype ι]

/-- The ideal whose quotient is `Λ_{s,t}` modulo `κ` copies of the forms. -/
def copiesIdeal (κ s t : ℕ) : Ideal (Λ F (Unknown K r κ)) :=
  outside F (truncated κ X X' Y Y' s t) ⊔ idealOf (copies κ f) univ

/-- The dimension of that quotient in the multidegree `d`. -/
def dimension (s t : ℕ) (d : Multidegree κ) : ℕ := hilbert Unknown.degree (copiesIdeal X X' Y Y' f κ s t) {d}

/-- The order of the copies does not matter. -/
theorem dimension_comp (s t : ℕ) (d : Multidegree κ) (σ : Equiv.Perm (Fin κ)) :
    dimension X X' Y Y' f s t (d.1, d.2 ∘ σ) = dimension X X' Y Y' f s t d := by
  suffices le : ∀ (d : Multidegree κ) (σ : Equiv.Perm (Fin κ)),
      dimension X X' Y Y' f s t d ≤ dimension X X' Y Y' f s t (d.1, d.2 ∘ σ) from
    le_antisymm (by simpa [Function.comp_def] using le (d.1, d.2 ∘ σ) σ.symm) (le d σ)
  refine fun d σ => hilbert_le_of_map (recopy σ).toLinearMap (fun u hu => ⟨recopy σ.symm u, ?_, ?_⟩) fun u _ mem => ?_
  · let ρ : Multidegree κ →+ Multidegree κ := ⟨⟨fun d => (d.1, d.2 ∘ σ), rfl⟩, fun _ _ => rfl⟩
    refine rename_mem_piece (w := fun v => ρ (Unknown.degree v)) ?_ (supported_mono ?_ hu)
    · rintro (_ | _) <;> simp [ρ, Unknown.degree, Pi.single_comp_equiv]
    · rintro m rfl
      exact (map_sum ρ _ m).symm
  · exact AlgHom.congr_fun (algHom_ext (φ := (recopy σ).comp (recopy σ.symm)) (ψ := .id F _) (by simp [recopy])) u
  · suffices copiesIdeal X X' Y Y' f κ s t ≤ (copiesIdeal X X' Y Y' f κ s t).comap (recopy σ) from this mem
    refine sup_le (fun _ h => Ideal.mem_sup_left (recopy_mem_outside σ h)) (idealOf_le.2 fun p _ => ?_)
    rw [Ideal.mem_comap, recopy_copies]
    exact Ideal.mem_sup_right (mem_idealOf (mem_univ _))

/-- Bounds `s` and `t` that exceed the degrees have no effect. -/
theorem dimension_min (s t : ℕ) (d : Multidegree κ) :
    dimension X X' Y Y' f (min d.1 s) (min (∑ c, d.2 c) t) d = dimension X X' Y Y' f s t d := by
  suffices le : ∀ s t s' t', min d.1 s' ≤ s → min (∑ c, d.2 c) t' ≤ t →
      dimension X X' Y Y' f s' t' d ≤ dimension X X' Y Y' f s t d from
    le_antisymm (le _ _ _ _ (by omega) (by omega)) (le _ _ _ _ le_rfl le_rfl)
  refine fun s t s' t' hs ht => hilbert_le_of_map .id (by simp) fun u hu mem => ?_
  have graded := multigraded_copies f (truncated κ X X' Y Y' s t)
  obtain ⟨c, deg, rest⟩ := graded.ideal.exists_multipliers graded.form hu mem
  have form := sub_mem hu (sum_mem fun p (_ : p ∈ univ) => mul_mem_piece (deg p) (graded.form p))
  refine mem_sup_idealOf.2 ⟨c, (mem_outside (isLowerSet_fewMarks ..)).2 fun m hm => by_contra fun nonzero => ?_⟩
  obtain rfl : degree Unknown.degree m = d := not_imp_comm.1 (mem_supported.1 form m) nonzero
  refine nonzero ((mem_outside (isLowerSet_fewMarks ..)).1 rest m ⟨hm.1, ?_⟩)
  have marked := (degree_mono bidegree (sdiff_subset (t := X'.disjSum (univ ×ˢ Y')))).trans (toBidegree_degree m).ge
  have few := hm.2
  simp only [degree_bidegree, toBidegree_apply, Prod.mk_le_mk] at marked
  omega

/-- One minor, whose size is at most the number of monomials of the multidegree `d`. -/
theorem exists_minor_dimension_le (s t : ℕ) (d : Multidegree κ) :
    ∃ P : (ι → Fin K × Fin r → F) → F, HasDegreeLEIn Function.uncurry P ((#X).choose d.1 * ∏ c, (#Y).choose (d.2 c)) ∧
      P f ≠ 0 ∧ ∀ g, P g ≠ 0 → dimension X X' Y Y' g s t d ≤ dimension X X' Y Y' f s t d := by
  let columns := (X.powersetCard d.1 ×ˢ Fintype.piFinset fun c => Y.powersetCard (d.2 c)).image
    fun A => A.1.disjSum {p : Fin κ × Fin r | p.2 ∈ A.2 p.1}
  have mem_columns (m) (free : m ⊆ X.disjSum (univ ×ˢ Y)) (deg : degree Unknown.degree m = d) : m ∈ columns := by
    obtain ⟨A, B, rfl⟩ : ∃ (A : Finset (Fin K)) (B : Fin κ → Finset (Fin r)), m = A.disjSum {p | p.2 ∈ B p.1} :=
      ⟨m.toLeft, fun c => {y | .inr (c, y) ∈ m}, by ext (_ | _) <;> simp⟩
    obtain rfl : d = (#A, fun c => #(B c)) := by
      rw [← deg, degree, sum_disjSum, sum_finset_product _ univ B (by simp)]
      ext <;> simp [Unknown.degree, Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
    exact mem_image.2 ⟨(A, B), by simpa [subset_iff] using free, rfl⟩
  obtain ⟨P, deg, nonzero, smaller⟩ := exists_minor_hilbert_le (v := Function.uncurry) (e := 1) (S := univ) (T := {d})
    (fun g => multigraded_copies g (truncated κ X X' Y Y' s t))
    (fun i _ => .sum fun j _ => .smul (HasDegreeLEIn.coord (i.2, j)) _) columns
    (fun m survives deg _ => mem_columns m (not_not.1 (mt monomial_mem_outside survives)).1 deg) f
  exact ⟨P, deg.mono (by grw [mul_one, card_image_le]; simp), nonzero, fun g hg => smaller g hg _ le_rfl⟩

variable {X X' Y Y' f}

/-- **The property `Reg` is guaranteed by a product of minors** that is nonzero at the example, and has degree at most
`R - 2`. -/
theorem exists_minors [CharP F 2] (reg : Reg f X X' Y Y' k a l b) :
    ∃ (P : (ι → Fin K × Fin r → F) → F) (d : ℕ), HasDegreeLEIn Function.uncurry P d ∧
      d + 2 ≤ minorsSize #X #Y k a l b ∧ P f ≠ 0 ∧ ∀ g, P g ≠ 0 → Reg g X X' Y Y' k a l b := by
  choose P deg nonzero smaller using exists_minor_dimension_le (κ := b) X X' Y Y' f
  refine ⟨fun g => ∏ i ∈ range (k + 1), ∏ j ∈ range (l + 1), ∏ a₀ ∈ range (a + 1), ∏ b₀ ∈ range (b + 1),
      ∏ e ∈ sortedDegrees b b₀, P (a₀ - i) (b₀ - j) (a₀, e) g, _,
    .prod fun _ _ => .prod fun _ _ => .prod fun _ _ => .prod fun _ _ => .prod fun _ _ => deg _ _ _, ?_,
    by simp [prod_eq_zero_iff, nonzero], fun g minors κ s t => ?_⟩
  · simp only [← mul_sum, ← sum_mul, sum_const, card_range, smul_eq_mul]
    have count := Nat.mul_le_mul_left ((k + 1) * (l + 1) * monomialsUpTo #X a) (sum_sortedDegrees_le b #Y b)
    have : 0 < (k + 1) * (l + 1) * monomialsUpTo #X a := Nat.mul_pos (by positivity) (monomialsUpTo_pos _ _)
    rw [minorsSize, ← monomialsUpTo]
    linarith
  simp only [prod_ne_zero_iff, mem_range_succ_iff] at minors
  -- In each multidegree, one of the minors shows that the quotient by `g` is no larger than that by `f`.
  have each (d : Multidegree b) (ha : d.1 ≤ min a (k + s)) (hb : ∑ c, d.2 c ≤ min b (l + t)) :
      dimension X X' Y Y' g s t d ≤ dimension X X' Y Y' f s t d := by
    obtain ⟨σ, sorted⟩ := exists_comp_mem_sortedDegrees d.2
    simpa only [dimension_comp, Nat.sub_sub_eq_min, dimension_min] using
      smaller _ _ _ g (minors (d.1 - s) (by omega) (∑ c, d.2 c - t) (by omega) d.1 (by omega) _ (by omega) _ sorted)
  -- So (Rank) applies to `b` copies, and these suffice.
  refine RegularCopies.all_copies (κ' := b) ?_ (min_le_left _ _) κ
  refine (reg b s t).of_hilbert_le { graded_copies b f with ideal := isHomogeneous_outside _ _ } (isLowerSet_Iic _)
    (graded_copies b g).form fun T sub => ?_
  have regrade : piece F bidegree T = piece F (Unknown.degree : Unknown K r b → _) (toBidegree ⁻¹' T) := by
    simp only [piece, Set.mem_preimage, toBidegree_degree]
  rw [hilbert, hilbert, regrade]
  exact hilbert_le_of_each_degree ((multigraded_copies g _).sup_idealOf _).ideal
    ((multigraded_copies f _).sup_idealOf _).ideal fun d hd => each d (sub hd).1 (sub hd).2

end
end DegreeFalls.SecondExample
