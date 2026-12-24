import SubgroupMembership.OneRelator.FreeByCyclic
import SubgroupMembership.OneRelator.SquareRoot

/-!
# An undecidable subgroup of `F₃` (Section 3)

A finitely generated subgroup `H` of `N ⋊ ℤ` meets `N` in the subgroup that a finite set generates under conjugation by one
element of `H`. The words that are tested in `E ≅ F₃ ⋊ ℤ` are commutators, so they lie in `F₃`.
-/

namespace SubgroupMembership

open SemidirectProduct (inl rightHom)
open scoped commutatorElement

variable {N : Type} [Group N]

namespace MappingTorus

variable {φ : Multiplicative ℤ →* MulAut N}

/-- Conjugation by an element of `N ⋊ ℤ`, as an automorphism of `N`. -/
def conj (g : N ⋊[φ] Multiplicative ℤ) : MulAut N := MulAut.conj g.left * φ g.right

theorem inl_conj (g : N ⋊[φ] Multiplicative ℤ) (n : N) : inl (conj g n) = g * inl n * g⁻¹ := by
  conv_rhs => rw [← SemidirectProduct.inl_left_mul_inr_right g]
  simp only [conj, MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv, SemidirectProduct.inl_aut, mul_inv_rev, mul_assoc]

theorem inl_conj_zpow (g : N ⋊[φ] Multiplicative ℤ) (k : ℤ) (n : N) :
    inl ((conj g ^ k) n) = g ^ k * inl n * (g ^ k)⁻¹ := by
  induction k using Int.induction_on generalizing n with
  | zero => simp
  | succ k ih => rw [zpow_add_one, MulAut.mul_apply, ih, inl_conj]; group
  | pred k ih =>
    obtain ⟨n, rfl⟩ := (conj g).surjective n
    rw [← MulAut.mul_apply, ← zpow_add_one, sub_add_cancel, ih, inl_conj]
    group

/-- A finitely generated subgroup `H` of `N ⋊ ℤ` meets `N` in the subgroup that the orbit of a finite set under conjugation
by one element of `H` generates. -/
theorem exists_orbit {H : Subgroup (N ⋊[φ] Multiplicative ℤ)} (fg : H.FG) :
    ∃ h ∈ H, ∃ X : Finset N, ∀ n, inl n ∈ H ↔ n ∈ orbitSubgroup (conj h) X := by
  classical
  -- an element `h` whose image generates the image of `H` in `ℤ`
  obtain ⟨h, hH, generates, free⟩ : ∃ h ∈ H, (∀ g ∈ H, ∃ k : ℤ, h.right ^ k = g.right) ∧
      ∀ k : ℤ, h.right ^ k = 1 → h ^ k = 1 := by
    obtain ⟨c, hc⟩ := (H.map rightHom).isCyclic_iff_exists_zpowers_eq_top.1 inferInstance
    obtain ⟨h, hH, rfl⟩ : c ∈ H.map rightHom := hc ▸ Subgroup.mem_zpowers c
    have generates (g) (hg : g ∈ H) : ∃ k : ℤ, h.right ^ k = g.right :=
      Subgroup.mem_zpowers_iff.1 (hc.ge ⟨g, hg, rfl⟩)
    by_cases trivial : h.right = 1
    · exact ⟨1, one_mem H, by simpa [trivial] using generates, by simp⟩
    · exact ⟨h, hH, generates, fun k hk => by simp [(IsMulTorsionFree.zpow_eq_one_iff_right trivial).1 hk]⟩
  obtain ⟨T, rfl⟩ := fg
  have split (g) (hg : g ∈ Subgroup.closure (T : Set (N ⋊[φ] Multiplicative ℤ))) :
      ∃ (u : N) (k : ℤ), g = inl u * h ^ k := by
    obtain ⟨k, hk⟩ := generates g hg
    have : g * (h ^ k)⁻¹ ∈ (inl : N →* _).range := by
      rw [SemidirectProduct.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, map_zpow]
      exact mul_inv_eq_one.2 hk.symm
    exact this.elim fun u hu => ⟨u, k, by simp [hu]⟩
  choose! u k eq using split
  have shift (j : ℤ) {n} (hn : n ∈ orbitSubgroup (conj h) (T.image u)) :
      (conj h ^ j) n ∈ orbitSubgroup (conj h) (T.image u) := by
    induction hn using Subgroup.closure_induction with
    | mem _ hx =>
      obtain ⟨x, hx, i, rfl⟩ := hx
      exact Subgroup.subset_closure ⟨x, hx, j + i, by simp [zpow_add]⟩
    | one => simp
    | mul _ _ _ _ a b => simpa using mul_mem a b
    | inv _ _ a => simpa using a
  refine ⟨h, hH, T.image u, fun n => ⟨fun mem => ?_, fun mem => ?_⟩⟩
  · have (g) (hg : g ∈ Subgroup.closure (T : Set (N ⋊[φ] Multiplicative ℤ))) :
        ∃ m ∈ orbitSubgroup (conj h) (T.image u), ∃ j : ℤ, g = inl m * h ^ j := by
      induction hg using Subgroup.closure_induction with
      | mem g hg =>
        exact ⟨u g, Subgroup.subset_closure ⟨_, Finset.mem_image_of_mem u hg, 0, by simp⟩, _,
          eq g (Subgroup.subset_closure hg)⟩
      | one => exact ⟨1, one_mem _, 0, by simp⟩
      | mul _ _ _ _ a b =>
        obtain ⟨⟨m, hm, i, rfl⟩, m', hm', j, rfl⟩ := And.intro a b
        exact ⟨_, mul_mem hm (shift i hm'), i + j, by rw [map_mul, inl_conj_zpow]; group⟩
      | inv _ _ a =>
        obtain ⟨m, hm, i, rfl⟩ := a
        exact ⟨_, shift (-i) (inv_mem hm), -i, by rw [inl_conj_zpow, map_inv]; group⟩
    obtain ⟨m, hm, j, e⟩ := this _ mem
    have : h.right ^ j = 1 := (map_zpow rightHom h j).symm.trans (by simpa using (congrArg rightHom e).symm)
    rw [free j this, mul_one] at e
    exact SemidirectProduct.inl_injective e ▸ hm
  · refine Subgroup.mem_comap.1 ((Subgroup.closure_le _).2 ?_ mem)
    rintro _ ⟨_, hx, i, rfl⟩
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hx
    have hg := Subgroup.subset_closure hg
    have : inl (u g) = g * (h ^ k g)⁻¹ := eq_mul_inv_of_mul_eq (eq g hg).symm
    rw [SetLike.mem_coe, Subgroup.mem_comap, inl_conj_zpow, this]
    exact mul_mem (mul_mem (zpow_mem hH i) (mul_mem hg (inv_mem (zpow_mem hH _)))) (inv_mem (zpow_mem hH i))

/-- The commutators `aᵏ c a⁻ᵏ c⁻¹` lie in `N`, and an algorithm writes them in its generators. -/
theorem exists_commutator_words {n : ℕ} (y : Group.Generators N (Fin n)) (a c : N ⋊[φ] Multiplicative ℤ) :
    ∃ word : ℕ → Word n, Primrec word ∧ ∀ k, inl (FreeGroup.evalWord y.val (word k)) = ⁅a ^ k, c⁆ := by
  obtain ⟨τ, hτ, acts⟩ := exists_translation (fun i => conj a (y.val i)) y
  obtain ⟨v, hv⟩ : ⁅a, c⁆ ∈ (inl : N →* _).range := by
    rw [SemidirectProduct.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_commutatorElement]
    exact (Commute.all _ _).commutator_eq
  obtain ⟨w, rfl⟩ := exists_word y v
  refine ⟨fun k => (fun l => τ l ++ w)^[k] [],
    .nat_iterate .id (.const []) (Primrec.list_append.comp (hτ.comp .snd) (.const w)).to₂, fun k => ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have : FreeGroup.evalWord (fun i => conj a (y.val i)) ((fun l => τ l ++ w)^[k] []) =
        conj a (FreeGroup.evalWord y.val ((fun l => τ l ++ w)^[k] [])) :=
      (FreeGroup.map_evalWord (conj a).toMonoidHom ..).symm
    beta_reduce at ih ⊢
    rw [Function.iterate_succ_apply', FreeGroup.evalWord_append, acts, this, map_mul, inl_conj, ih, hv]
    simp only [commutatorElement_def]
    group

end MappingTorus

/-- **Section 3.** The subgroup of `E` meets `F₃` in an undecidable subgroup that an orbit generates. -/
theorem E.orbitUndecidable : OrbitUndecidable := by
  obtain ⟨φ, ⟨e⟩⟩ := E.freeByCyclic
  obtain ⟨x, hx, inj, first, hard⟩ := Complexity.exists_undecidable_listing
  obtain ⟨H, fg, mem_iff⟩ := OneRelator.exists_subgroup hx.computable inj first
  obtain ⟨h, -, X, orbit⟩ := MappingTorus.exists_orbit (fg_map fg e.toMonoidHom)
  obtain ⟨n, ⟨y⟩⟩ := Group.fg_iff_nonempty_finite_generators.1 (inferInstance : Group.FG (F 3))
  obtain ⟨word, computed, spells⟩ := MappingTorus.exists_commutator_words y (e (.of 0)) (e OneRelator.s⁻¹)
  have exponent : Complexity.TuringComputable fun k : ℕ => 2 ^ k - 1 := by computable
  refine ⟨MappingTorus.conj h, X, .of_reduction hard y.val (fun k => word (2 ^ k - 1))
    (computed.to_comp.comp exponent.computable).turingComputable fun k => ?_⟩
  rw [← mem_iff, SetLike.mem_coe, ← orbit, spells, ← map_pow, ← map_commutatorElement]
  simp [OneRelator.ladder, OneRelator.toE_a, commutatorElement_def, e.injective.eq_iff, -map_mul, -map_inv]

end SubgroupMembership
