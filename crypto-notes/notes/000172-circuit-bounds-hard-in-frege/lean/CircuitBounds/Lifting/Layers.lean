import CircuitBounds.Basics.Switches
import Shared.Probability.Basic
/-!
# Two layers for each level of depth

One layer of masking turns a `k`-DNF into a disjunction of `2k + 1` trees of height `3h`. Running these in sequence would make
the height grow from level to level. But their disjunction is a `3h`-DNF whatever `k` is, and a second layer turns that into
one tree of height `21h²`.
-/
namespace CircuitBounds
variable {V V' V'' I : Type} {Ψ : Constraints V} {Ψ' : Constraints V'} {Ψ'' : Constraints V''} {h k r : ℕ}

/-! ## Ways to represent a DNF -/

/-- The disjunction of the trees weakly represents `F`. -/
structure JointlyRepresent (trees : I → Tree V) (Ψ : Constraints V) (F : DNF V) : Prop where
  one : ∀ i β, (trees i).Branch β true → ∃ θ ∈ F, ∀ y, β.Holds y → θ.Holds y
  zero : ∀ θ ∈ F, ∃ i, ∀ β, (trees i).Branch β false → Ψ.OneImplies fun y => β.Holds y → ¬θ.Holds y

/-- As weak representation, except that a term is ruled out only after `r` further questions. -/
structure Tree.Represents (T : Tree V) (Ψ : Constraints V) (r : ℕ) (F : DNF V) : Prop where
  one : ∀ β, T.Branch β true → ∃ θ ∈ F, ∀ y, β.Holds y → θ.Holds y
  zero : ∀ θ ∈ F, ∃ check : Tree V, check.height ≤ r ∧
    ∀ β γ c, T.Branch β false → check.Branch γ c → Ψ.OneImplies fun y => β.Holds y → γ.Holds y → ¬θ.Holds y

section Projecting
variable {ρ : Projection V' V} {F : DNF V'}

theorem Tree.implies_term_project {T : Tree V'} (one : ∀ β, T.Branch β true → ∃ θ ∈ F, ∀ y, β.Holds y → θ.Holds y)
    (β : Term V) (image : (T.project ρ).Branch β true) : ∃ θ ∈ F.project ρ, ∀ y, β.Holds y → θ.Holds y := by
  obtain ⟨β, branch, rfl⟩ := Tree.branch_project.1 image
  obtain ⟨θ, mem, implies⟩ := one β branch
  exact ⟨_, ⟨θ, mem, rfl⟩, fun y => by simpa using implies _⟩

theorem JointlyRepresent.project {trees : I → Tree V'} (h : JointlyRepresent trees Ψ' F) (reduces : ρ.Reduces Ψ' Ψ) :
    JointlyRepresent (fun i => (trees i).project ρ) Ψ (F.project ρ) := by
  refine ⟨fun i => Tree.implies_term_project (h.one i), ?_⟩
  rintro _ ⟨θ, mem, rfl⟩
  refine (h.zero θ mem).imp fun i excludes β image => ?_
  obtain ⟨β, branch, rfl⟩ := Tree.branch_project.1 image
  simpa using (excludes β branch).project reduces

theorem Tree.Represents.project {T : Tree V'} (h : T.Represents Ψ' r F) (reduces : ρ.Reduces Ψ' Ψ) :
    (T.project ρ).Represents Ψ r (F.project ρ) := by
  refine ⟨Tree.implies_term_project h.one, ?_⟩
  rintro _ ⟨θ, mem, rfl⟩
  obtain ⟨check, height, excludes⟩ := h.zero θ mem
  refine ⟨check.project ρ, by simpa, fun β γ c image image' => ?_⟩
  obtain ⟨β, first, rfl⟩ := Tree.branch_project.1 image
  obtain ⟨γ, second, rfl⟩ := Tree.branch_project.1 image'
  simpa using (excludes β γ c first second).project reduces

theorem DNF.project_trans (ρ' : Projection V'' V') (F : DNF V'') :
    F.project (ρ'.trans ρ) = (F.project ρ').project ρ := by
  have atom : Atom.project (ρ'.trans ρ) = Atom.project ρ ∘ Atom.project ρ' := funext fun a => by
    cases a
    exacts [rfl, (Atom.project_is ..).symm]
  have term : Term.project (ρ'.trans ρ) = Term.project ρ ∘ Term.project ρ' := funext fun θ => by simp [Term.project, atom]
  rw [DNF.project, term, Set.image_comp]
  rfl

end Projecting

/-- Trees can be run in sequence, to find the disjunction of their results. -/
theorem Tree.exists_sequence (trees : I → Tree V) (height : ∀ i, (trees i).height ≤ k) (l : List I) :
    ∃ T : Tree V, T.height ≤ l.length * k ∧ (∀ β, T.Branch β true → ∃ i, ∃ γ ⊆ β, (trees i).Branch γ true) ∧
      ∀ β, T.Branch β false → ∀ i ∈ l, ∃ γ ⊆ β, (trees i).Branch γ false := by
  induction l with
  | nil => exact ⟨.leaf false, Nat.zero_le _, nofun, by simp⟩
  | cons i l ih =>
    obtain ⟨T, small, one, zero⟩ := ih
    refine ⟨(trees i).bind fun b => cond b (.leaf true) T, ?_, fun β branch => ?_, fun β branch => ?_⟩
    · refine (height_bind_le _ (Bool.forall_bool.2 ⟨small, Nat.zero_le _⟩)).trans ?_
      have := height i
      rw [List.length_cons, Nat.succ_mul]
      omega
    · obtain ⟨γ, _ | _, δ, first, second, rfl⟩ := branch_bind.1 branch
      · obtain ⟨j, ε, sub, branch⟩ := one δ second
        exact ⟨j, ε, List.subset_append_of_subset_right _ sub, branch⟩
      · exact ⟨i, γ, by simp, first⟩
    · obtain ⟨γ, _ | _, δ, first, second, rfl⟩ := branch_bind.1 branch
      · exact List.forall_mem_cons.2 ⟨⟨γ, by simp, first⟩,
          fun j hj => (zero δ second j hj).imp fun _ h => ⟨List.subset_append_of_subset_right _ h.1, h.2⟩⟩
      · cases second

theorem JointlyRepresent.isSimple {q : ℕ} {trees : Fin q → Tree V} {F : DNF V} (h : JointlyRepresent trees Ψ F)
    (height : ∀ i, (trees i).height ≤ k) : F.IsSimple Ψ (q * k) := by
  obtain ⟨T, small, one, zero⟩ := Tree.exists_sequence trees height (List.finRange q)
  refine ⟨T, by simpa using small, fun β branch => ?_, fun β branch θ mem => ?_⟩
  · obtain ⟨i, γ, sub, branch⟩ := one β branch
    obtain ⟨θ, mem, implies⟩ := h.one i γ branch
    exact ⟨θ, mem, fun y hy => implies y fun a ha => hy a (sub ha)⟩
  · obtain ⟨i, excludes⟩ := h.zero θ mem
    obtain ⟨γ, sub, branch⟩ := zero β branch i (List.mem_finRange i)
    exact (excludes γ branch).mono fun y excludes hy => excludes fun a ha => hy a (sub ha)

/-! ## Choosing the projections -/

/-- By the union bound, one projection serves for all groups of a few DNFs. -/
theorem Switches.exists_projection {μ} (switches : Switches μ Ψ' Ψ k h) (S : Finset I) (few : S.card * (2 * k + 1) < 2 ^ h)
    (F : I → DNF V') (width : ∀ j, ∀ θ ∈ F j, θ.length ≤ k) :
    ∃ ρ : Projection V' V, ρ.Reduces Ψ' Ψ ∧ ∀ j ∈ S, ∃ trees : Fin (2 * k + 1) → Tree V,
      (∀ i, (trees i).height ≤ 3 * h) ∧ JointlyRepresent trees Ψ ((F j).project ρ) := by
  choose group unlikely using fun j => switches.simplifies (F j) (width j)
  let Fails (p : I × Fin (2 * k + 1)) (ρ) := ¬(DNF.project ρ {θ | θ ∈ F p.1 ∧ group p.1 θ = p.2}).IsSimple Ψ (3 * h)
  have total : (μ.pr fun ρ => ∃ p ∈ S ×ˢ Finset.univ, Fails p ρ) < 1 := calc
    _ ≤ ∑ p ∈ S ×ˢ Finset.univ, μ.pr (Fails p) := μ.pr_exists_mem_le ..
    _ ≤ ∑ _p ∈ S ×ˢ (Finset.univ : Finset (Fin (2 * k + 1))), (1 / 2 ^ h : ℝ) := Finset.sum_le_sum fun p _ => unlikely p.1 p.2
    _ < 1 := by
      rw [Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div,
        div_lt_one (by positivity)]
      exact_mod_cast few
  obtain ⟨ρ, possible, good⟩ := (Law.pr_pos_iff (μ := μ) (E := fun ρ => ¬∃ p ∈ S ×ˢ Finset.univ, Fails p ρ)).1
    (by rw [Law.pr_not]; linarith)
  refine ⟨ρ, switches.reduces ρ possible, fun j hj => ?_⟩
  choose trees height represents using fun i => not_not.1 fun fails => good ⟨(j, i), by simpa, fails⟩
  refine ⟨trees, height, fun i β branch => ?_, ?_⟩
  · obtain ⟨_, ⟨θ, mem, rfl⟩, implies⟩ := (represents i).one β branch
    exact ⟨_, ⟨θ, mem.1, rfl⟩, implies⟩
  · rintro _ ⟨θ, mem, rfl⟩
    exact ⟨group j θ, fun β branch => (represents _).zero β branch _ ⟨θ, ⟨mem, rfl⟩, rfl⟩⟩

/-- Any family of fewer than `2ʰ / 43h²` DNFs of width `k` gets trees of height `21h²` under some reduction of `Ψ'` to `Ψ`. -/
def Simplifies (Ψ' : Constraints V') (Ψ : Constraints V) (k h : ℕ) : Prop :=
  ∀ {I : Type} (S : Finset I), S.card * (43 * h ^ 2) < 2 ^ h → ∀ F : I → DNF V', (∀ j, ∀ θ ∈ F j, θ.length ≤ k) →
    ∃ ρ : Projection V' V, ρ.Reduces Ψ' Ψ ∧
      ∀ j ∈ S, ∃ T : Tree V, T.height ≤ 21 * h ^ 2 ∧ T.Represents Ψ (3 * h) ((F j).project ρ)

/-- For the width `3h`, the trees of the groups are run in sequence. -/
theorem Switches.exists_projection_narrow {μ} (switches : Switches μ Ψ' Ψ (3 * h) h) (pos : 0 < h) (S : Finset I)
    (few : S.card * (43 * h ^ 2) < 2 ^ h) (F : I → DNF V') (width : ∀ j, ∀ θ ∈ F j, θ.length ≤ 3 * h) :
    ∃ ρ : Projection V' V, ρ.Reduces Ψ' Ψ ∧ ∀ j ∈ S, ((F j).project ρ).IsSimple Ψ (21 * h ^ 2) := by
  obtain ⟨ρ, reduces, all⟩ := switches.exists_projection S
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by nlinarith)) few) F width
  refine ⟨ρ, reduces, fun j hj => ?_⟩
  obtain ⟨trees, height, represent⟩ := all j hj
  obtain ⟨T, height, represents⟩ := represent.isSimple height
  exact ⟨T, by nlinarith, represents⟩

/-- **The first level of depth takes one layer.** -/
theorem simplifies_of_one_layer {μ} (switches : Switches μ Ψ' Ψ (3 * h) h) (pos : 0 < h) : Simplifies Ψ' Ψ 1 h := by
  intro I S few F width
  obtain ⟨ρ, reduces, all⟩ := switches.exists_projection_narrow pos S few F fun j θ mem => (width j θ mem).trans (by omega)
  refine ⟨ρ, reduces, fun j hj => ?_⟩
  obtain ⟨T, height, represents⟩ := all j hj
  exact ⟨T, height, represents.one, fun θ mem =>
    ⟨.leaf true, Nat.zero_le _, fun β _ _ branch _ => (represents.zero β branch θ mem).mono fun _ h hβ _ => h hβ⟩⟩

/-- **Each further level takes two.** -/
theorem simplifies_of_two_layers {μ' μ} (outer : Switches μ' Ψ'' Ψ' (21 * h ^ 2) h) (inner : Switches μ Ψ' Ψ (3 * h) h)
    (pos : 0 < h) : Simplifies Ψ'' Ψ (21 * h ^ 2) h := by
  intro I S few F width
  obtain ⟨ρ', reduces', all⟩ := outer.exists_projection S (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by nlinarith)) few) F width
  choose trees height represent using all
  -- The 1-branches of the trees form a narrow DNF, to which the inner layer is applied.
  let G (j : I) : DNF V' := {γ | ∃ hj i, (trees j hj i).Branch γ true}
  obtain ⟨ρ, reduces, all⟩ := inner.exists_projection_narrow pos S few G
    fun j γ ⟨hj, i, branch⟩ => branch.length_le.trans (height j hj i)
  refine ⟨ρ'.trans ρ, reduces'.trans reduces, fun j hj => ?_⟩
  obtain ⟨T, small, represents⟩ := all j hj
  have represent := (represent j hj).project reduces
  rw [DNF.project_trans]
  refine ⟨T, small, fun β branch => ?_, fun θ mem => ?_⟩
  · obtain ⟨_, ⟨γ, ⟨_, i, branch⟩, rfl⟩, first⟩ := represents.one β branch
    obtain ⟨θ, mem, second⟩ := represent.one i _ (Tree.branch_project.2 ⟨γ, branch, rfl⟩)
    exact ⟨θ, mem, fun y hy => second y (first y hy)⟩
  · -- Run the tree of the group of θ. The result 0 rules out θ, and the result 1 is ruled out by T.
    obtain ⟨i, excludes⟩ := represent.zero θ mem
    refine ⟨(trees j hj i).project ρ, by simpa using height j hj i, fun β γ c first second => ?_⟩
    cases c
    · exact (excludes γ second).mono fun _ h _ => h
    · obtain ⟨γ, branch, rfl⟩ := Tree.branch_project.1 second
      exact (represents.zero β first _ ⟨γ, ⟨hj, i, branch⟩, rfl⟩).mono fun _ h hβ hγ => (h hβ hγ).elim

end CircuitBounds
