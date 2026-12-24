import DepthHierarchy.Adversary
import DepthHierarchy.Evaluation
import DepthHierarchy.Sequents
/-!
# An adversary who answers questions about formulas

Once formulas have become shallow decision trees, the adversary for the ordering principle can be asked about whole formulas.
This is all that the lower bounds need to know about evaluations. The set of formulas need not be closed under subformulas,
because a disjunction that no rule takes apart can have any tree at all.
-/
namespace DepthHierarchy
open ProofSystems Complexity LK
variable {U V : Type}

/-- An adversary who defends `Φ` against a questioner who remembers the values of `r` formulas. At each moment it `Shows` a set
of formulas that it claims are true. The claims falsify no clause, and they respect negation and the disjunctions in `𝒟`. -/
structure Defender (Φ : CNF U) (𝒟 : Formula U → Prop) (r : ℕ) where
  Shows : Set (Formula U) → Prop
  start : ∃ K, Shows K
  /-- The questioner holds the adversary to some of its claims, and asks about further formulas. -/
  move {K} : Shows K → ∀ kept asked : List (Formula U), (∀ φ ∈ kept, φ ∈ K) → kept.length + asked.length ≤ r →
    ∃ K', Shows K' ∧ (∀ φ ∈ kept, φ ∈ K') ∧ ∀ φ ∈ asked, φ ∈ K' ∨ φ.neg ∈ K'
  one_value {K φ} : Shows K → φ ∈ K → φ.neg ∉ K
  or_true {K Θ} : Shows K → 𝒟 (.or Θ) → .or Θ ∈ K → ∃ θ ∈ Θ, θ ∈ K
  or_false {K Θ} : Shows K → 𝒟 (.or Θ) → (Formula.or Θ).neg ∈ K → ∀ θ ∈ Θ, θ ∉ K
  safe {K C} : Shows K → C ∈ Φ → ∃ l ∈ C, (Formula.lit l).neg ∉ K

/-- Any `S` formulas with `d` levels above a bottom level of fan-in `k` are respected by some defender of `Φ`, which respects
all the bottom gates as well. -/
def Defensible (Φ : CNF U) (d k S r : ℕ) : Prop :=
  ∀ 𝒟 : List (Formula U), 𝒟.length ≤ S → (∀ φ ∈ 𝒟, DepthFanIn d k φ) →
    Nonempty (Defender Φ (fun φ => φ ∈ 𝒟 ∨ DepthFanIn 0 k φ) r)

namespace Defender

/-! ## Formulas as gates -/

/-- A gate is a variable or a disjunction. -/
abbrev Gate (U : Type) := U ⊕ List (Formula U)

/-- Every formula is a gate or the negation of one. -/
def signed : Formula U → Literal (Gate U)
  | .lit l => (.inl l.1, l.2)
  | .or Θ => (.inr Θ, true)
  | .and Θ => (.inr (Θ.map Formula.neg), false)

theorem signed_neg (φ : Formula U) : signed φ.neg = negate (signed φ) := by
  cases φ <;> simp [signed, Function.comp_def]

/-- The tree that looks for a true literal in a list of literals. -/
def anyOf : List (Formula U) → DecisionTree U Bool
  | .lit l :: Θ => .query l.1 fun c => if c = l.2 then .leaf true else anyOf Θ
  | _ => .leaf false

theorem depth_anyOf (Θ : List (Formula U)) : (anyOf Θ).depth ≤ Θ.length := by
  induction Θ with
  | nil => exact le_rfl
  | cons θ Θ ih => rcases θ with ⟨v, _ | _⟩ | _ | _ <;> simp [anyOf, DecisionTree.depth, ih]

theorem anyOf_decides (Φ : CNF U) (ls : List (Literal U)) : LocallyDecides Φ (anyOf (ls.map .lit)) fun π => ∃ l ∈ ls, l ∈ π := by
  intro π hπ b
  induction ls with
  | nil => rintro rfl; simp
  | cons l ls ih =>
    rintro ⟨c, hc, h⟩
    simp only [List.mem_cons, exists_eq_or_imp]
    by_cases same : c = l.2
    · subst same
      simp only [ite_true] at h
      exact iff_of_true h.symm (.inl hc)
    · simp only [ite_eq_right same] at h
      exact (ih h).trans (or_iff_right fun hl => same (hπ.unique hc hl)).symm

/-- The number of levels above the bottom gates of fan-in `k`. -/
noncomputable def level (k : ℕ) : Gate U → ℕ
  | .inl _ => 0
  | .inr Θ => sInf {d | DepthFanIn d k (.or Θ)}

theorem level_le {d k} {φ : Formula U} (h : DepthFanIn d k φ) : level k (signed φ).1 ≤ d := by
  cases φ with
  | lit l => exact Nat.zero_le d
  | or Θ => exact Nat.sInf_le h
  | and Θ => exact Nat.sInf_le (by simpa using h.neg)

theorem depthFanIn_level {d k} {Θ : List (Formula U)} (h : DepthFanIn d k (.or Θ)) : DepthFanIn (level k (.inr Θ)) k (.or Θ) :=
  Nat.sInf_mem (s := {d | DepthFanIn d k (.or Θ)}) ⟨d, h⟩

theorem _root_.DepthHierarchy.LK.DepthFanIn.disjunct {d k} {Θ : List (Formula U)} {θ} (h : DepthFanIn (d + 1) k (.or Θ))
    (hθ : θ ∈ Θ) : DepthFanIn d k θ := by
  cases h with
  | bottomOr _ => obtain ⟨l, _, rfl⟩ := List.mem_map.1 hθ; exact .lit l
  | or h => exact h θ hθ

theorem level_lt {k} {Θ : List (Formula U)} {θ} (pos : 0 < level k (.inr Θ)) (hθ : θ ∈ Θ) :
    level k (signed θ).1 < level k (.inr Θ) := by
  obtain ⟨d, hd⟩ := Nat.nonempty_of_pos_sInf pos
  have h := depthFanIn_level hd
  rw [← Nat.sub_add_cancel pos] at h
  have := level_le (h.disjunct hθ)
  omega

open Classical in
/-- The bottom gates are trees of height `k`. A disjunction above them is true as soon as one of its members is. -/
noncomputable def layers (k : ℕ) (𝒟 : List (Formula U)) : Layers U (Gate U) where
  level := level k
  input := Sum.elim (fun v => .query v .leaf) fun Θ => anyOf (Θ.take k)
  Fires g L := ∃ Θ, g = .inr Θ ∧ ∃ θ ∈ Θ, signed θ ∈ L
  layered := by
    rintro _ L L' pos lower ⟨Θ, rfl, θ, hθ, h⟩
    exact ⟨Θ, rfl, θ, hθ, lower _ (level_lt pos hθ) h⟩
  gates := (𝒟.map fun φ => (signed φ).1).toFinset

variable {k : ℕ} {𝒟 : List (Formula U)}

theorem layers_few : (layers k 𝒟).gates.card ≤ 𝒟.length := by
  classical
  exact (List.toFinset_card_le _).trans (List.length_map _).le

theorem layers_narrow (g : Gate U) : Narrow 1 ((layers k 𝒟).Fires g) := by
  rintro L ⟨Θ, rfl, θ, hθ, h⟩
  exact ⟨[signed θ], le_rfl, List.forall_mem_singleton.2 h, fun L' h' => ⟨Θ, rfl, θ, hθ, h' _ (.head _)⟩⟩

theorem layers_shallow (hk : 1 ≤ k) : ∀ g, ((layers k 𝒟).input g).depth ≤ k
  | .inl _ => hk
  | .inr _ => (depth_anyOf _).trans (List.length_take_le _ _)

/-! ## From an evaluation to a defender -/

variable {Φ : CNF U} {τ : CNF V} {d D : ℕ} (E : Evaluation (layers k 𝒟) Φ τ d D)

/-- The formulas that `π` forces. -/
def forced (π : Set (Literal V)) : Set (Formula U) := {φ | signed φ ∈ known E.tree π}

theorem neg_mem_forced {π} {φ : Formula U} : φ.neg ∈ forced E π ↔ Reaches (E.tree (signed φ).1) π (!(signed φ).2) := by
  rw [forced, Set.mem_ofPred, signed_neg]
  rfl

theorem lit_mem_forced {π l} : .lit l ∈ forced E π ↔ l ∈ E.σ.pull π :=
  (E.inputs (.inl l.1) rfl π l.2).trans ⟨fun ⟨_, h, e⟩ => by cases (e : _ = _); exact h, fun h => ⟨l.2, h, rfl⟩⟩

/-- Conditions (b) and (c) of Definition 15.1. -/
theorem or_decides (deep : ∀ φ ∈ 𝒟, DepthFanIn d k φ) {Θ} (h : .or Θ ∈ 𝒟 ∨ DepthFanIn 0 k (.or Θ)) :
    LocallyDecides τ (E.tree (.inr Θ)) fun π => ∃ θ ∈ Θ, θ ∈ forced E π := by
  classical
  intro π hπ b hb
  by_cases bottom : DepthFanIn 0 k (.or Θ)
  · rw [E.inputs (.inr Θ) (Nat.le_zero.1 (level_le bottom))] at hb
    obtain ⟨ls, short, rfl⟩ : ∃ ls : List (Literal U), ls.length ≤ k ∧ Θ = ls.map .lit := by
      cases bottom with | bottomOr short => exact ⟨_, short, rfl⟩
    simp only [layers, Sum.elim_inr] at hb
    rw [List.take_of_length_le (by simpa using short)] at hb
    refine (anyOf_decides Φ ls _ (E.preserves π hπ) b hb).trans ?_
    simp only [List.mem_map, exists_exists_and_eq_and, lit_mem_forced]
  · have mem := h.resolve_right bottom
    have pos : 0 < level k (.inr Θ) := Nat.pos_of_ne_zero fun e => bottom (e ▸ depthFanIn_level (deep _ mem))
    have gate : .inr Θ ∈ (layers k 𝒟).gates := List.mem_toFinset.2 (List.mem_map.2 ⟨_, mem, rfl⟩)
    exact (E.decides _ gate pos (level_le (deep _ mem)) π hπ b hb).trans
      ⟨fun ⟨_, e, h⟩ => by cases e; exact h, fun h => ⟨Θ, rfl, h⟩⟩

variable {t : ℕ} {H : PartialAssignment V → Prop}

theorem keep_only (S : τ.Strategy t H) {π} (h : H π) {kept : List (Formula U)} (sub : ∀ φ ∈ kept, φ ∈ forced E (answers π)) :
    ∃ π', H π' ∧ π'.length ≤ kept.length * D ∧ ∀ φ ∈ kept, φ ∈ forced E (answers π') := by
  have narrow : Narrow kept.length fun L => ∀ φ ∈ kept, signed φ ∈ L := fun L hL =>
    ⟨kept.map signed, (List.length_map _).le, List.forall_mem_map.2 hL, fun _ => List.forall_mem_map.1⟩
  obtain ⟨π', short, sub, enough⟩ := narrow.comp_known E.shallow _ sub
  exact ⟨π', S.forget π π' h sub, short, enough _ fun _ hl => hl⟩

theorem ask_all (S : τ.Strategy t H) {π} (h : H π) (asked : List (Formula U)) (room : π.length + asked.length * D ≤ t) :
    ∃ π', H π' ∧ π ⊆ π' ∧ ∀ φ ∈ asked, φ ∈ forced E (answers π') ∨ φ.neg ∈ forced E (answers π') := by
  induction asked generalizing π with
  | nil => exact ⟨π, h, List.Subset.refl _, by simp⟩
  | cons φ rest ih =>
    rw [List.length_cons, Nat.succ_mul] at room
    have := E.shallow (signed φ).1
    obtain ⟨π₁, b, h₁, sub₁, short, reaches⟩ := ask S (E.tree (signed φ).1) h (by omega)
    obtain ⟨π₂, h₂, sub₂, decided⟩ := ih h₁ (by omega)
    refine ⟨π₂, h₂, List.Subset.trans sub₁ sub₂, List.forall_mem_cons.2 ⟨?_, decided⟩⟩
    have reaches := reaches.mono (answers_mono sub₂)
    rcases Bool.eq_or_eq_not b (signed φ).2 with rfl | rfl
    · exact .inl reaches
    · exact .inr ((neg_mem_forced E).2 reaches)

/-- An evaluation by trees of height `D`, and an adversary against `r D` remembered answers, make a defender. -/
def ofEvaluation {r : ℕ} (S : τ.Strategy t H) (room : r * D ≤ t) (deep : ∀ φ ∈ 𝒟, DepthFanIn d k φ) :
    Defender Φ (fun φ => φ ∈ 𝒟 ∨ DepthFanIn 0 k φ) r where
  Shows K := ∃ π, H π ∧ K = forced E (answers π)
  start := ⟨_, [], S.empty, rfl⟩
  move := by
    rintro _ ⟨π, h, rfl⟩ kept asked sub few
    obtain ⟨π₁, h₁, short, still⟩ := keep_only E S h sub
    have := Nat.mul_le_mul_right D few
    rw [Nat.add_mul] at this
    obtain ⟨π₂, h₂, sub, decided⟩ := ask_all E S h₁ asked (by omega)
    exact ⟨_, ⟨π₂, h₂, rfl⟩, fun φ hφ => Reaches.mono (still φ hφ) (answers_mono sub), decided⟩
  one_value := by
    rintro _ φ ⟨π, h, rfl⟩ yes no
    rw [neg_mem_forced] at no
    simpa using Reaches.unique (consistent_answers S h) yes no
  or_true := by
    rintro _ Θ ⟨π, h, rfl⟩ hΘ yes
    exact (or_decides E deep hΘ _ (consistent_answers S h) true yes).1 rfl
  or_false := by
    rintro _ Θ ⟨π, h, rfl⟩ hΘ no θ hθ yes
    rw [neg_mem_forced] at no
    exact Bool.false_ne_true ((or_decides E deep hΘ _ (consistent_answers S h) false no).2 ⟨θ, hθ, yes⟩)
  safe := by
    rintro _ C ⟨π, h, rfl⟩ hC
    obtain ⟨l, hl, safe⟩ := (E.preserves _ (consistent_answers S h)).safe C hC
    exact ⟨l, hl, by rwa [Formula.neg, lit_mem_forced]⟩

end Defender
end DepthHierarchy
