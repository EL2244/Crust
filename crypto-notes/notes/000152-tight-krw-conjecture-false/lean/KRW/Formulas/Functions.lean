import KRW.Formulas.Calculus

/-! # The measure of a total or partial function is the least cost of deciding it -/

noncomputable section

namespace KRW

open Complexity

variable {α ι κ : Type} [Bits α] {M : Measure} {d : ℝ}

namespace Measure

theorem of_nonneg (f : BoolFn ι) : 0 ≤ M.of f := by cases M <;> simp [of, lg_nonneg]

theorem of_le_cost (F : DeMorganFormula ι) : M.of F.eval ≤ M.cost F := by
  cases M
  · exact Nat.cast_le.2 (Nat.sInf_le ⟨F, rfl, rfl⟩)
  · exact lg_mono (Nat.sInf_le ⟨F, rfl, rfl⟩)

variable [Finite ι] [Finite κ]

theorem Decides.var (i : ι) : M.Decides 0 fun x : ι → Bool => x i = true := (Computes.proj (IsProj.apply i)).eq_true

theorem decides_iff_formula {f : BoolFn ι} :
    M.Decides d (f · = true) ↔ ∃ F : DeMorganFormula ι, F.eval = f ∧ M.cost F ≤ d := by
  constructor
  · rintro ⟨F, cost, hF⟩
    refine ⟨F.subst fun i => .lit i.1 true, funext fun x => ?_,
      (cost_subst le_rfl (fun _ => (cost_lit _ _).le) F).trans (by linarith)⟩
    rw [F.eval_subst, ← Bool.eq_iff_iff.2 (hF x)]
    refine congrArg _ (funext fun i => ?_)
    change (x i.1 == true) = decide ((if x i.1 then 1 else 0 : F2) = 1)
    cases x i.1 <;> rfl
  · rintro ⟨F, rfl, cost⟩
    exact (Decides.formula F le_rfl Decides.var).mono (by linarith)

/-- Any function on `n` bits is an OR over its truth table. -/
theorem decides_truthTable (f : BoolFn ι) : M.Decides (Nat.card ι + lg (Nat.card ι) + 2) (f · = true) := by
  classical
  have := Fintype.ofFinite ι
  have lit (a : ι → Bool) (i : ι) : M.Decides 0 fun x : ι → Bool => x i = a i := by
    cases a i
    exacts [(Decides.var i).not.congr (by simp), .var i]
  have row (a : ι → Bool) := Decides.all le_rfl le_rfl (lit a)
  refine ((Decides.exists_mem (s := {a | f a}) (b := Fintype.card ι) (by positivity)
    (lg_le_natCast_iff.2 ((Finset.card_le_univ _).trans (by simp))) fun a _ => row a).mono ?_).congr ?_
  · rw [Nat.card_eq_fintype_card]
    linarith
  · simp [← funext_iff]

theorem exists_cost_eq (M : Measure) (f : BoolFn ι) : ∃ F : DeMorganFormula ι, F.eval = f ∧ M.cost F = M.of f := by
  obtain ⟨F₀, h₀, -⟩ := decides_iff_formula.1 (decides_truthTable (M := M) f)
  cases M
  · obtain ⟨F, hF, e⟩ := Nat.sInf_mem (s := {d | ∃ F : DeMorganFormula ι, F.eval = f ∧ F.depth = d}) ⟨_, F₀, h₀, rfl⟩
    exact ⟨F, hF, congrArg Nat.cast e⟩
  · obtain ⟨F, hF, e⟩ := Nat.sInf_mem (s := {d | ∃ F : DeMorganFormula ι, F.eval = f ∧ F.size = d}) ⟨_, F₀, h₀, rfl⟩
    exact ⟨F, hF, congrArg lg e⟩

theorem decides_of (M : Measure) (f : BoolFn ι) : M.Decides (M.of f) (f · = true) :=
  decides_iff_formula.2 ((M.exists_cost_eq f).imp fun _ h => ⟨h.1, h.2.le⟩)

theorem of_le_iff {f : BoolFn ι} : M.of f ≤ d ↔ M.Decides d (f · = true) := by
  refine ⟨(M.decides_of f).mono, fun h => ?_⟩
  obtain ⟨F, rfl, cost⟩ := decides_iff_formula.1 h
  exact (of_le_cost F).trans cost

theorem of_le_depth (f : BoolFn ι) : M.of f ≤ depth.of f := of_le_iff.2 (decides_of _ f).of_depth

theorem logSize_le_of (f : BoolFn ι) : logSize.of f ≤ M.of f := of_le_iff.2 (decides_of _ f).to_logSize

theorem of_le_truthTable {m : ℕ} (f : BoolFn (Fin m)) : M.of f ≤ m + lg m + 2 := by
  simpa using of_le_iff.2 (decides_truthTable (M := M) f)

/-- A function applied to bits that have been computed already. -/
theorem Decides.boolFn (f : BoolFn ι) {v : α → ι → Bool} (hd : 0 ≤ d) (h : ∀ i, M.Decides d fun x => v x i = true) :
    M.Decides (M.of f + d) fun x => f (v x) = true := (M.decides_of f).comp (.pi hd fun i => (h i).computes_bool)

/-- A projection of `f` is no harder than `f`. -/
theorem of_proj_le (f : BoolFn ι) (φ : (κ → Bool) → ι → Bool) (h : IsProj φ := by fun_prop) :
    M.of (fun x => f (φ x)) ≤ M.of f := of_le_iff.2 ((M.decides_of f).comp_proj φ h)

/-- Renaming the variables and adding unused ones changes nothing. -/
theorem of_rename (f : BoolFn ι) {e : ι → κ} (he : e.Injective) : M.of (fun x : κ → Bool => f fun i => x (e i)) = M.of f := by
  refine (of_proj_le f _).antisymm ?_
  simpa only [he.extend_apply] using
    of_proj_le (M := M) (fun x : κ → Bool => f fun i => x (e i)) fun y => Function.extend e y fun _ => false

/-- The obvious formula for a composition. -/
theorem of_comp_le (f : BoolFn ι) (g : BoolFn κ) : M.of (f ⋄ g) ≤ M.of f + M.of g :=
  of_le_iff.2 (.boolFn f (of_nonneg g) fun i => (M.decides_of g).comp_proj fun (x : ι × κ → Bool) j => x (i, j))

theorem nonConstant_of_pos {f : BoolFn ι} (h : 0 < M.of f) : f.NonConstant := by
  by_contra const
  simp only [BoolFn.NonConstant, not_exists, not_not] at const
  exact h.not_ge (of_le_iff.2 ((Decides.const le_rfl (f default = true)).congr fun x => by rw [const default x]))

end Measure

theorem exists_size_eq [Finite ι] (f : BoolFn ι) : ∃ F : DeMorganFormula ι, F.eval = f ∧ F.size = L f :=
  let ⟨F, hF, _⟩ := Measure.depth.exists_cost_eq f
  Nat.sInf_mem (s := {s | ∃ F : DeMorganFormula ι, F.eval = f ∧ F.size = s}) ⟨_, F, hF, rfl⟩

/-! ## Partial functions -/

variable {f : PartialFn ι} {g : PartialFn κ} {F : BoolFn ι} {G : BoolFn κ} {b : Bool}

@[simp] theorem mem_toPartial {x : ι → Bool} : b ∈ F.toPartial x ↔ F x = b := Part.mem_some_iff.trans eq_comm

theorem PartialFn.mem_comp {x : ι × κ → Bool} : b ∈ (f ⋄ₚ g) x ↔ ∃ y : ι → Bool, (∀ i, y i ∈ g fun j => x (i, j)) ∧ b ∈ f y :=
  Part.mem_assert_iff.trans ⟨fun ⟨defined, hb⟩ => ⟨_, fun i => Part.get_mem (defined i), hb⟩,
    fun ⟨y, hy, hb⟩ => ⟨fun i => (hy i).fst, by rwa [funext fun i => (hy i).snd]⟩⟩

@[simp] theorem toPartial_comp (F : BoolFn ι) (G : BoolFn κ) : F.toPartial ⋄ₚ G.toPartial = (F ⋄ G).toPartial :=
  funext fun _ => Part.assert_pos fun _ => trivial

/-- Either version speaks of every non-constant total function. -/
theorem BoolFn.NonConstant.allowed (h : G.NonConstant) (V : Version) : V.Allows G.toPartial := by
  obtain ⟨x, y, ne⟩ := h
  refine ⟨fun b => ?_, fun _ => rfl⟩
  obtain e | e : G x = b ∨ G y = b := by cases b <;> grind
  exacts [⟨x, mem_toPartial.2 e⟩, ⟨y, mem_toPartial.2 e⟩]

theorem BoolFn.extends_toPartial (F : BoolFn ι) : F.Extends F.toPartial := fun _ _ => mem_toPartial.1

theorem BoolFn.Extends.comp (hF : F.Extends f) (hG : G.Extends g) : (F ⋄ G).Extends (f ⋄ₚ g) := fun x b hb => by
  obtain ⟨y, hy, hb⟩ := PartialFn.mem_comp.1 hb
  exact (congrArg F (funext fun i => hG _ _ (hy i))).trans (hF y b hb)

namespace Measure

theorem ofPartial_le_of (h : G.Extends g) : M.ofPartial g ≤ M.of G :=
  csInf_le ⟨0, Set.forall_mem_image.2 fun G _ => of_nonneg G⟩ ⟨G, h, rfl⟩

variable [Finite ι] [Finite κ]

theorem exists_extension (M : Measure) (g : PartialFn κ) : ∃ G : BoolFn κ, G.Extends g ∧ M.of G = M.ofPartial g := by
  classical
  have some : {G : BoolFn κ | G.Extends g}.Nonempty :=
    ⟨fun x => (g x).getOrElse false, fun x b hb => (Part.getOrElse_of_dom _ hb.fst _).trans hb.snd⟩
  exact (some.image M.of).csInf_mem (Set.toFinite _)

theorem ofPartial_le_iff : M.ofPartial g ≤ d ↔ ∃ p, M.Decides d p ∧ ∀ x, ∀ b ∈ g x, (p x ↔ b = true) := by
  classical
  refine ⟨fun le => ?_, fun ⟨p, cheap, right⟩ => ?_⟩
  · obtain ⟨G, hG, e⟩ := M.exists_extension g
    exact ⟨_, of_le_iff.1 (e.trans_le le), fun x b hb => by rw [hG x b hb]⟩
  · exact (ofPartial_le_of (G := fun x => p x) fun x b hb => by simp [right x b hb]).trans (of_le_iff.2 (by simpa using cheap))

@[simp] theorem ofPartial_toPartial (F : BoolFn ι) : M.ofPartial F.toPartial = M.of F := by
  obtain ⟨G, hG, e⟩ := M.exists_extension F.toPartial
  rw [← e, show G = F from funext fun x => hG x _ (mem_toPartial.2 rfl)]

/-- To extend the outer function does not make a composition easier. -/
theorem ofPartial_comp_le_of_extends (hF : F.Extends f) : M.ofPartial (f ⋄ₚ g) ≤ M.ofPartial (F.toPartial ⋄ₚ g) := by
  obtain ⟨H, hH, e⟩ := M.exists_extension (F.toPartial ⋄ₚ g)
  refine e ▸ ofPartial_le_of fun x b hb => hH x b ?_
  obtain ⟨y, hy, hb⟩ := PartialFn.mem_comp.1 hb
  exact PartialFn.mem_comp.2 ⟨y, hy, mem_toPartial.2 (hF y b hb)⟩

end Measure

end KRW
