import Superquadratic.Contradiction.Profiles
/-!
# One assignment from several outcomes (Section 13.3)

We choose a state for each of the fourteen zones. No outcome makes them all compatible, since its tables are legal, but
any two neighbors are compatible in an outcome that matches their table. We splice the flips of all these outcomes into
one assignment ξ. A local expression sees only two adjacent zones, so it cannot tell ξ from a real pair. The nonlocal
ones are evaluated from their parts. Then every listed inference is sound under ξ, which makes the first false line true.
-/
noncomputable section
namespace Superquadratic
open Finset

/-- The table of whichever of the zones z and z + 1 is even. -/
def tableAt (z : Zone) : Fin 7 := ⟨(z + 1).val / 2, by omega⟩

theorem tableAt_eq_iff : ∀ {y z : Zone}, y.val % 2 = 0 → (tableAt y = tableAt z ↔ y = z ∨ y = z + 1) := by decide

namespace Pool
variable [Parameters] {π : Refutation}

/-- The states ζ_z around the cylinder. Each has a reference index or the new index of its table. -/
structure Loop (𝓑 : Pool π) where
  index : 𝓑.Member → Zone → Index
  sum : Zone → Word
  index_eq : ∀ z, (∃ j ∈ 𝓑.reference, ∀ ω, index ω z = j) ∨ (z.val % 2 = 0 ∧ ∀ ω, index ω z = 𝓑.new ω (tableAt z))
  sum_succ : ∀ ω z, tableAt z ∈ 𝓑.matched ω → sum (z + 1) = sum z + entry (𝓑.world ω).renumbered z (index ω z)

namespace Loop
variable {𝓑 : Pool π} (o : Loop 𝓑)

def state (ω : 𝓑.Member) (z : Zone) : State := ⟨z, o.index ω z, o.sum z⟩

/-- The assignment that the states of the zones z and z + 1 define in one outcome. -/
def pairAt (ω : 𝓑.Member) (z : Zone) : Atom Variable → Bool := (𝓑.world ω).pairValue (o.state ω z) (o.state ω (z + 1))

/-- According to its common profile, the atom flips in the state of zone z. -/
def FlipsAt (α : Atom Variable) (z : Zone) : Prop :=
  ∃ ω L, 𝓑.Describes ω {tableAt z} L ∧ α ∈ π.Γ L ∧ (𝓑.world ω).FlipsIn α (o.state ω z)

open Classical in
/-- val(α): the common base value, negated if the atom flips at the bottom or in one of the fourteen states. -/
def val : Atom Variable → Bool :=
  negateOn {α | (∃ ω L, 𝓑.Describes ω ∅ L ∧ α ∈ π.Γ L ∧ (𝓑.world ω).FlipsAtBottom α) ∨ ∃ z, o.FlipsAt α z}
    fun α => ∃ ω L, 𝓑.Describes ω ∅ L ∧ α ∈ π.Γ L ∧ (𝓑.world ω).scene.base α = true

open Classical in
/-- The value of an expression under ξ: brackets that are not always local are evaluated from their parts. -/
def value : Expression Variable → Bool
  | .var v => o.val (.var v)
  | .const c => c
  | .not E => !value E
  | .and E F => value E && value F
  | .bracket F => if 𝓑.AlwaysLocal F then o.val (.bracket F) else value F

/-- The spliced assignment. -/
def ξ : Atom Variable → Bool
  | .var v => o.value (.var v)
  | .bracket F => o.value (.bracket F)

theorem eval_ξ (E : Expression Variable) : E.eval o.ξ = o.value E := by induction E <;> simp [ξ, value, *]

variable {ω : 𝓑.Member} {L : Fin π.length} {α : Atom Variable} {E : Expression Variable} {z y : Zone}

theorem ξ_eq_val (always : 𝓑.AlwaysLocal E) (hα : α ∈ insert (.bracket E) E.atoms) : o.ξ α = o.val α := by
  cases α with
  | var v => rfl
  | bracket F =>
    refine ite_eq_left ?_
    rcases mem_insert.1 hα with same | mem
    · rwa [Atom.bracket.inj same]
    · exact fun ω J sub card G hG => always ω J sub card G (mem_insert_of_mem (Expression.mem_enclosed_iff.2 ⟨_, mem, hG⟩))

theorem index_mem (ω : 𝓑.Member) (hy : y = z ∨ y = z + 1) : o.index ω y ∈ 𝓑.indices ω {tableAt z} := by
  rcases o.index_eq y with ⟨j, hj, eq⟩ | ⟨even, eq⟩ <;> rw [eq]
  · exact mem_union_left _ hj
  · exact mem_union_right _ (mem_image_of_mem _ (mem_singleton.2 ((tableAt_eq_iff even).2 hy)))

theorem isPair (describes : 𝓑.Describes ω {tableAt z} L) :
    (𝓑.world ω).IsPair (𝓑.indices ω {tableAt z}) (o.state ω z) (o.state ω (z + 1)) :=
  ⟨⟨rfl, o.sum_succ ω z (singleton_subset_iff.1 describes.1)⟩, o.index_mem ω (.inl rfl), o.index_mem ω (.inr rfl)⟩

variable (consistent : 𝓑.Consistent)
include consistent

/-- An outcome that matches the table at z shows the common flips in the zones z and z + 1. -/
theorem flipsAt_iff (describes : 𝓑.Describes ω {tableAt z} L) (mem : α ∈ π.Γ L) (hy : y = z ∨ y = z + 1) :
    o.FlipsAt α y ↔ (𝓑.world ω).FlipsIn α (o.state ω y) := by
  have same (ω' L') (describes' : 𝓑.Describes ω' {tableAt y} L') (mem' : α ∈ π.Γ L') :
      (𝓑.world ω).FlipsIn α (o.state ω y) ↔ (𝓑.world ω').FlipsIn α (o.state ω' y) := by
    refine World.flipsIn_iff_of_profile_eq ?_ _ _
    rcases o.index_eq y with ⟨j, hj, eq⟩ | ⟨even, eq⟩ <;> rw [eq, eq]
    · exact (consistent.agree (C := ∅) (by simp) (describes.of_subset (empty_subset _))
        (describes'.of_subset (empty_subset _)) mem mem').reference j hj
    · rw [← (tableAt_eq_iff even).2 hy] at describes
      exact (consistent.agree (by simp) describes describes' mem mem').new _ (mem_singleton_self _)
  refine ⟨fun ⟨ω', L', describes', mem', flips⟩ => (same ω' L' describes' mem').2 flips, fun flips => ?_⟩
  obtain ⟨ω', describes'⟩ := consistent.exists_describes describes.listed (C := {tableAt y}) (by simp)
  exact ⟨ω', L, describes', mem, (same ω' L describes' mem).1 flips⟩

/-- **Lemma 13.3(b).** On an always local expression and its bracket, ξ is the assignment of a pair in a single outcome. -/
theorem ξ_eq_pairAt (always : 𝓑.AlwaysLocal E) (cover : ∀ y ∈ 𝓑.zones L E, y = z ∨ y = z + 1)
    (describes : 𝓑.Describes ω {tableAt z} L) (hα : α ∈ insert (.bracket E) E.atoms) (mem : α ∈ π.Γ L) :
    o.ξ α = o.pairAt ω z α := by
  obtain ⟨j, hj⟩ := 𝓑.reference_nonempty
  have common (P : Profile → Prop) :
      (∃ ω' L', 𝓑.Describes ω' ∅ L' ∧ α ∈ π.Γ L' ∧ P ((𝓑.world ω').profile α j)) ↔ P ((𝓑.world ω).profile α j) :=
    have blind := describes.of_subset (empty_subset _)
    ⟨fun ⟨ω', L', describes', mem', h⟩ => (consistent.agree (by simp) describes' blind mem' mem).reference j hj ▸ h,
      fun h => ⟨ω, L, blind, mem, h⟩⟩
  -- The atom flips in none of the other twelve states.
  have elsewhere (y) (flips : o.FlipsAt α y) : y = z ∨ y = z + 1 := by
    obtain ⟨ω', describes'⟩ := consistent.exists_describes describes.listed (C := {tableAt y}) (by simp)
    obtain ⟨x, zone, high, flips⟩ := (o.flipsAt_iff consistent describes' mem (.inl rfl)).1 flips
    obtain ⟨β, hβ, flips⟩ : (𝓑.world ω').scene.Notices E ((𝓑.world ω').version (o.state ω' y)) x := by
      rcases mem_insert.1 hα with rfl | hα
      exacts [(Scene.flips_bracket.1 flips).1, ⟨α, hα, flips⟩]
    exact cover y ⟨ω', _, describes', β, hβ, _, o.index_mem ω' (.inl rfl), o.sum y, x, zone, high, flips⟩
  have states : (∃ y, o.FlipsAt α y) ↔ o.FlipsAt α z ∨ o.FlipsAt α (z + 1) := by
    refine ⟨fun ⟨y, flips⟩ => ?_, fun h => h.elim (⟨_, ·⟩) (⟨_, ·⟩)⟩
    rcases elsewhere y flips with rfl | rfl
    exacts [.inl flips, .inr flips]
  rw [o.flipsAt_iff consistent describes mem (.inl rfl), o.flipsAt_iff consistent describes mem (.inr rfl)] at states
  rw [o.ξ_eq_val always hα]
  refine negateOn_congr (or_congr (common (·.atBottom)) states) (Bool.eq_iff_iff.2 ?_)
  simp only [decide_eq_true_eq]
  exact common (·.base = true)

theorem eval_ξ_eq_pairAt (always : 𝓑.AlwaysLocal E) (cover : ∀ y ∈ 𝓑.zones L E, y = z ∨ y = z + 1)
    (describes : 𝓑.Describes ω {tableAt z} L) (atoms : E.atoms ⊆ π.Γ L) : E.eval o.ξ = E.eval (o.pairAt ω z) :=
  Expression.eval_congr fun _ hα => o.ξ_eq_pairAt consistent always cover describes (mem_insert_of_mem hα) (atoms hα)

/-- **Step 1.** ξ satisfies the equations of every listed line. -/
theorem ξ_equation (listed : 𝓑.Listed L) (mem : .bracket E ∈ π.Γ L) (atoms : E.atoms ⊆ π.Γ L) :
    o.ξ (.bracket E) = E.eval o.ξ := by
  by_cases always : 𝓑.AlwaysLocal E
  · have level : E.level < s := π.level_le L _ mem
    obtain ⟨z, cover⟩ := consistent.exists_cover listed atoms level.le always
    obtain ⟨ω, describes⟩ := consistent.exists_describes listed (C := {tableAt z}) (by simp)
    rw [o.ξ_eq_pairAt consistent always cover describes (mem_insert_self _ _) mem,
      o.eval_ξ_eq_pairAt consistent always cover describes atoms]
    exact World.pairValue_bracket level (always ω _ describes.1 (by simp) E (mem_insert_self _ _)) (o.isPair describes)
      fun y hy => cover y ⟨ω, _, describes, hy⟩
  · rw [eval_ξ]
    exact ite_eq_right always

/-- **Step 2.** ξ satisfies L* and every listed line before it. A premise is either listed itself, or it is a local line
before the first false one. -/
theorem ξ_satisfies (derived : ¬(π.line 𝓑.first).Initial constraints)
    (earlier : ∀ ω c, ∀ L < 𝓑.first, ¬(𝓑.world ω).IsFalse (𝓑.indices ω {c}) (π.line L)) (L : Fin π.length)
    (le : L ≤ 𝓑.first) (listed : 𝓑.Listed L) : (π.line L).eval o.ξ = true := by
  induction L using WellFoundedLT.induction with | _ L ih => ?_
  rcases π.step L with initial | follows
  · rcases consistent.listed_iff.1 listed with rfl | nonlocal
    exacts [(derived initial).elim, (nonlocal fun _ _ _ _ => World.local_of_initial initial).elim]
  refine follows o.ξ ?_ fun _ => o.ξ_equation consistent listed
  rintro _ ⟨L', lt, rfl⟩ atoms
  by_cases always : 𝓑.AlwaysLocal (π.line L')
  · obtain ⟨z, cover⟩ := consistent.exists_cover listed atoms (π.balanced L').level_le always
    obtain ⟨ω, describes⟩ := consistent.exists_describes listed (C := {tableAt z}) (by simp)
    rw [o.eval_ξ_eq_pairAt consistent always cover describes atoms, ← Bool.not_eq_false]
    exact fun falsified => earlier ω _ L' (lt_of_lt_of_le lt le) ⟨always ω _ describes.1 (by simp), _, _,
      o.isPair describes, fun y hy => cover y ⟨ω, _, describes, hy⟩, falsified⟩
  · exact ih L' lt (le_trans (le_of_lt lt) le) (consistent.listed_iff.2 (.inr always))

/-- **Step 3.** ξ falsifies L*, if in every outcome this line is local, covered by z and falsified by the pair at z. -/
theorem ξ_falsifies (always : 𝓑.AlwaysLocal (π.line 𝓑.first))
    (covers : ∀ ω c, (𝓑.world ω).Covers (𝓑.indices ω {c}) z (π.line 𝓑.first))
    (falsified : ∀ ω, (π.line 𝓑.first).eval (o.pairAt ω z) = false) : (π.line 𝓑.first).eval o.ξ = false := by
  obtain ⟨ω, describes⟩ := consistent.exists_describes (consistent.listed_iff.2 (.inl rfl)) (C := {tableAt z}) (by simp)
  rw [o.eval_ξ_eq_pairAt consistent always (fun y ⟨ω, c, _, hy⟩ => covers ω c y hy) describes (π.atoms_subset _)]
  exact falsified ω

end Loop
end Pool
end Superquadratic
