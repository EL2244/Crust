import FregeModP.Matchings.Board
/-!
# A CNF that is locally true on a board has an interpretation

The paper gives an identity for each kind of clause. Its argument for Tseitin formulas covers all of them, so it is
the only one used here. Turn each matching into an assignment. Suppose that each clause looks only at the partners of
a few vertices, and is true whenever these are all matched. Then it follows from the equations in low degree.
-/
noncomputable section
namespace FregeModP
open ProofSystems Finset Submodule
variable {p m n r : ℕ} {V α ι : Type}

/-- The vertex `v` is matched in `μ`. -/
def Covers (μ : Matching m n) (v : Vertex m n) : Prop := ∃ e ∈ μ.1, e ∈ cellsAt v

/-- The value `f μ` depends only on the cells of `μ` at the vertices `W`. -/
def Determines (W : Finset (Vertex m n)) (f : Matching m n → α) : Prop :=
  ∀ μ ν, (∀ v ∈ W, ∀ e ∈ cellsAt v, e ∈ μ.1 ↔ e ∈ ν.1) → f μ = f ν

/-- For each clause, at most `r` vertices determine its variables under the assignment `x μ`, and the clause is true
whenever they are matched. -/
def LocallyTrue (r : ℕ) (x : Matching m n → V → Bool) (Φ : CNF V) : Prop :=
  ∀ C ∈ Φ, ∃ W, #W ≤ r ∧ (∀ l ∈ C, Determines W (x · l.1)) ∧ ∀ μ, (∀ v ∈ W, Covers μ v) → C.Holds (x μ)

variable {W : Finset (Vertex m n)} {f : Matching m n → ZMod p} {x : Matching m n → V → Bool} {Φ Ψ : CNF V}

/-- To have a given partner, or none, is an event of degree one: its indicator is some x_e, or u_v. -/
theorem same_partner_mem (μ : Matching m n) (v : Vertex m n) :
    indicator p (fun ν : Matching m n => ∀ e ∈ cellsAt v, e ∈ μ.1 ↔ e ∈ ν.1) ∈ (board p m n).B 1 := by
  by_cases covered : Covers μ v
  · obtain ⟨e, he, hv⟩ := covered
    refine mem_of_eq (monomial_mem (σ := {e}) le_rfl) (indicator_congr fun ν => ?_)
    rw [singleton_subset_iff]
    exact ⟨fun same => (same e hv).1 he, fun hν e' hv' =>
      ⟨fun h => μ.2.eq_of_cellsAt he h hv hv' ▸ hν, fun h => ν.2.eq_of_cellsAt hν h hv hv' ▸ he⟩⟩
  · refine mem_of_eq (Equations.Filtered.I_le_B 1 (unmatched_mem v)) (funext fun ν => ?_)
    rw [unmatched_apply, indicator_apply]
    exact if_congr (by unfold Covers at covered; grind) rfl rfl

/-- A function that `W` determines has degree at most the size of `W`. -/
theorem Determines.degree (h : Determines W f) : f ∈ (board p m n).B #W := by
  let view (μ : Matching m n) := {e ∈ μ.1 | ∃ v ∈ W, e ∈ cellsAt v}
  have same_view (μ ν) : view μ = view ν ↔ ∀ v ∈ W, ∀ e ∈ cellsAt v, e ∈ μ.1 ↔ e ∈ ν.1 := by
    simp only [view, Finset.ext_iff, mem_filter]
    grind
  have split : f = ∑ σ ∈ univ.image view, f * indicator p (σ = view ·) := funext fun ν => by
    rw [Finset.sum_apply, sum_eq_single_of_mem _ (mem_image_of_mem view (mem_univ ν)) fun σ _ ne => by simp [ne]]
    simp
  rw [split]
  refine sum_mem (forall_mem_image.2 fun μ _ => ?_)
  have := (board p m n).prod_mem (s := W) fun v _ => same_partner_mem (p := p) μ v
  rw [mul_one, prod_indicator] at this
  refine mem_of_eq (smul_mem _ (f μ) this) (funext fun ν => ?_)
  simp only [Pi.mul_apply, Pi.smul_apply, ← same_view, smul_eq_mul]
  by_cases same : view μ = view ν
  · rw [h μ ν ((same_view μ ν).1 same)]
  · simp [same]

/-- If it also vanishes whenever the vertices of `W` are matched, then it is a test. -/
theorem Determines.test (h : Determines W f) (vanishes : ∀ μ, (∀ v ∈ W, Covers μ v) → f μ = 0) :
    f ∈ (board p m n).I (2 * #W) := by
  have covered := (board p m n).prod_sub_prod_mem (s := W) (f := fun v => 1 - unmatched p v) (g := fun _ => 1)
    (fun _ _ => Equations.one_mem _ 1) fun v _ => by simpa using unmatched_mem (p := p) v
  have zero : f * ∏ v ∈ W, (1 - unmatched p v) = 0 := funext fun μ => by
    simp only [Pi.mul_apply, Finset.prod_apply, Pi.sub_apply, Pi.one_apply, unmatched_apply]
    by_cases! all : ∀ v ∈ W, Covers μ v
    · simp [vanishes μ all]
    · obtain ⟨v, hv, free⟩ := all
      exact mul_eq_zero_of_right _ (prod_eq_zero hv (by rw [ite_eq_left fun e he hv => free ⟨e, he, hv⟩, sub_self]))
  exact mem_of_eq (neg_mem ((board p m n).mul_test h.degree covered (by omega))) (by simp [mul_sub, zero])

/-- The identity 1 = ∏ (1 - ℓ_j) + ∑ h_i ℓ_i, where h_i is the product of the first factors. -/
theorem Determines.clause_identity {C : Clause V} {M : Submodule (ZMod p) (Matching m n → ZMod p)}
    (determined : ∀ l ∈ C, Determines W (x · l.1))
    (multiples : ∀ h, Determines W h → ∀ l ∈ C, h * indicator p (x · l.1 = l.2) ∈ M) :
    Determines W (indicator p fun μ => ¬C.Holds (x μ)) ∧ 1 - indicator p (fun μ => ¬C.Holds (x μ)) ∈ M := by
  classical
  refine ⟨fun μ ν same => ?_, ?_⟩
  · have := fun l hl => determined l hl μ ν same
    simp [show C.Holds (x μ) ↔ C.Holds (x ν) by unfold Clause.Holds; grind]
  match C with
  | [] => exact mem_of_eq (zero_mem _) (funext fun μ => by simp [Clause.Holds])
  | l :: C =>
    obtain ⟨cofactor, rest⟩ := clause_identity (C := C) (fun l hl => determined l (.tail _ hl))
      fun h hh l hl => multiples h hh l (.tail _ hl)
    refine mem_of_eq (add_mem rest (multiples _ cofactor l (.head _))) (funext fun μ => ?_)
    have : Clause.Holds (l :: C) (x μ) ↔ x μ l.1 = l.2 ∨ Clause.Holds C (x μ) := List.exists_mem_cons_iff ..
    by_cases h : x μ l.1 = l.2 <;> simp [this, h]

/-- **A CNF that is locally true has an interpretation.** -/
theorem LocallyTrue.interprets (h : LocallyTrue r x Φ) : (board p m n).Interprets (2 * r) Φ := by
  classical
  -- The variables that occur in no clause are set to false.
  let Occurs (v : V) := ∃ C ∈ Φ, ∃ l ∈ C, l.1 = v
  refine ⟨fun v μ => if Occurs v then x μ v else false, fun v => ?_, fun C hC => ?_⟩
  · by_cases occurs : Occurs v
    · simp only [ite_eq_left occurs]
      obtain ⟨C, hC, l, hl, rfl⟩ := occurs
      obtain ⟨W, few, determined, -⟩ := h C hC
      refine Equations.mono_B _ (Determines.degree (W := W) fun μ ν same => ?_) (by omega)
      simp [determined l hl μ ν same]
    · exact mem_of_eq (zero_mem _) (indicator_eq_zero (by simp [occurs]))
  · obtain ⟨W, few, determined, holds⟩ := h C hC
    refine (Determines.clause_identity (p := p) determined fun h hh l hl => ?_).elim fun falsity identity =>
      mem_of_eq (add_mem_sup (Equations.mono_I _ (falsity.test fun μ all => by simp [holds μ all]) (by omega)) identity)
        (by ring)
    have occurs : Occurs l.1 := ⟨C, hC, l, hl, rfl⟩
    exact Submodule.mul_mem_mul (Equations.mono_B _ hh.degree (by omega))
      (subset_span ⟨l, hl, by simp only [ite_eq_left occurs]⟩)

/-! ## The kinds of clauses -/

theorem LocallyTrue.append (h : LocallyTrue r x Φ) (h' : LocallyTrue r x Ψ) : LocallyTrue r x (Φ ++ Ψ) :=
  List.forall_mem_append.2 ⟨h, h'⟩

theorem LocallyTrue.forEach [Fintype ι] {Φ : ι → CNF V} (h : ∀ i, LocallyTrue r x (Φ i)) :
    LocallyTrue r x (forEach Φ) :=
  fun C hC => (mem_forEach.1 hC).elim fun i => h i C

theorem LocallyTrue.atLeastOne {S : Finset V} (few : #W ≤ r) (determined : ∀ a ∈ S, Determines W (x · a))
    (some : ∀ μ, (∀ v ∈ W, Covers μ v) → ∃ a ∈ S, x μ a) : LocallyTrue r x (atLeastOne S) := by
  intro C hC
  rw [mem_atLeastOne.1 hC]
  exact ⟨W, few, by simpa only [List.forall_mem_map, mem_toList], by simpa [Clause.Holds] using some⟩

theorem LocallyTrue.atMostOne {S : Finset V} (few : #W ≤ r) (determined : ∀ a ∈ S, Determines W (x · a))
    (unique : ∀ μ, ∀ a ∈ S, ∀ b ∈ S, x μ a → x μ b → a = b) : LocallyTrue r x (atMostOne S) := by
  intro C hC
  obtain ⟨a, ha, b, hb, ne, rfl⟩ := mem_atMostOne.1 hC
  refine ⟨W, few, by simp [determined a ha, determined b hb], fun μ _ => ?_⟩
  have := unique μ a ha b hb
  simp only [Clause.Holds, List.exists_mem_cons_iff]
  grind

theorem LocallyTrue.exactlyOne {S : Finset V} (few : #W ≤ r) (determined : ∀ a ∈ S, Determines W (x · a))
    (some : ∀ μ, (∀ v ∈ W, Covers μ v) → ∃ a ∈ S, x μ a) (unique : ∀ μ, ∀ a ∈ S, ∀ b ∈ S, x μ a → x μ b → a = b) :
    LocallyTrue r x (FregeModP.atLeastOne S ++ FregeModP.atMostOne S) :=
  .append (.atLeastOne few determined some) (.atMostOne few determined unique)

end FregeModP
