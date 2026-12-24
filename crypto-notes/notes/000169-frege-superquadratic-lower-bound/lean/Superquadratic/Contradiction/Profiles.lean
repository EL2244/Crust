import Superquadratic.LocalLines.Basic
import Superquadratic.LocalLines.FirstFalse
/-!
# Outcomes that agree on the listed atoms (Section 13.3)

We have a pool of outcomes with different tables, and a vector v* of seven entries. No outcome selects all of these
entries, but any five are selected by some outcome. Which lines two indices make nonlocal, and how the atoms of their
inferences respond to a third index, depends only on the three entries selected. So any two such descriptions of one atom
can be compared within a single outcome, and they must agree.
-/
noncomputable section
namespace Superquadratic
open Finset
variable [Parameters] {π : Refutation}

/-- How an atom responds to the states with one index. The index itself is not recorded. -/
@[ext] structure Profile where
  base : Bool
  atBottom : Prop
  inState : Zone → Word → Prop

def World.profile (W : World) (α : Atom Variable) (j : Index) : Profile :=
  ⟨W.scene.base α, W.FlipsAtBottom α, fun z P => W.FlipsIn α ⟨z, j, P⟩⟩

theorem World.flipsIn_iff_of_profile_eq {W W' : World} {α : Atom Variable} {j j' : Index}
    (h : W.profile α j = W'.profile α j') (z : Zone) (P : Word) : W.FlipsIn α ⟨z, j, P⟩ ↔ W'.FlipsIn α ⟨z, j', P⟩ :=
  (congrArg (·.inState z P) h).to_iff

/-- Outcomes that share their reference indices and their first false line. -/
structure Pool (π : Refutation) where
  Member : Type
  world : Member → World
  /-- The new indices. -/
  new : Member → Fin 7 → Index
  /-- The tables in which the outcome selects the entry that v* prescribes. -/
  matched : Member → Finset (Fin 7)
  /-- The set I₀. -/
  reference : Finset Index
  reference_nonempty : reference.Nonempty
  /-- The number of the line L*. -/
  first : Fin π.length

namespace Pool
variable (𝓑 : Pool π)

/-- The reference indices, and the new indices of the tables in J. -/
def indices (ω : 𝓑.Member) (J : Finset (Fin 7)) : Finset Index := 𝓑.reference ∪ J.image (𝓑.new ω)

/-- The line is L*, or the indices of J make it nonlocal. -/
def Lists (ω : 𝓑.Member) (J : Finset (Fin 7)) (L : Fin π.length) : Prop :=
  L = 𝓑.first ∨ ¬(𝓑.world ω).Local (𝓑.indices ω J) (π.line L)

/-- In two outcomes, an atom responds alike to the reference indices and to the new indices of the tables in C. -/
structure Agree (ω ω' : 𝓑.Member) (C : Finset (Fin 7)) (α : Atom Variable) : Prop where
  reference : ∀ j ∈ 𝓑.reference, (𝓑.world ω).profile α j = (𝓑.world ω').profile α j
  new : ∀ c ∈ C, (𝓑.world ω).profile α (𝓑.new ω c) = (𝓑.world ω').profile α (𝓑.new ω' c)

/-- What Lemmas 12.1 and 13.1 provide. The second condition says that outcomes which match J and C send the same message
about them. -/
structure Consistent : Prop where
  exists_matched : ∀ J : Finset (Fin 7), J.card ≤ 5 → ∃ ω, J ⊆ 𝓑.matched ω
  same_report : ∀ {J C : Finset (Fin 7)} {ω ω' L}, J.card ≤ 2 → C.card ≤ 1 → J ∪ C ⊆ 𝓑.matched ω →
    J ∪ C ⊆ 𝓑.matched ω' → 𝓑.Lists ω J L → 𝓑.Lists ω' J L ∧ ∀ α ∈ π.Γ L, 𝓑.Agree ω ω' C α

/-- The outcome matches C, and also matches one or two tables that list the line L. Such an outcome is an authority on how
the atoms in Γ(L) respond to the new indices of C. -/
def Describes (ω : 𝓑.Member) (C : Finset (Fin 7)) (L : Fin π.length) : Prop :=
  C ⊆ 𝓑.matched ω ∧ ∃ J ⊆ 𝓑.matched ω, J.card ≤ 2 ∧ 𝓑.Lists ω J L

def Listed (L : Fin π.length) : Prop := ∃ ω, 𝓑.Describes ω ∅ L

def AlwaysLocal (E : Expression Variable) : Prop :=
  ∀ ω, ∀ J ⊆ 𝓑.matched ω, J.card ≤ 2 → (𝓑.world ω).Local (𝓑.indices ω J) E

/-- Z(E): the zones in which an atom of E flips, in some outcome that describes the line L. -/
def zones (L : Fin π.length) (E : Expression Variable) : Set Zone :=
  {z | ∃ ω c, 𝓑.Describes ω {c} L ∧ z ∈ (𝓑.world ω).zones (𝓑.indices ω {c}) E}

variable {𝓑} {ω ω' : 𝓑.Member} {C C' : Finset (Fin 7)} {L L' : Fin π.length} {α : Atom Variable}
  {E : Expression Variable}

theorem Describes.of_subset (h : 𝓑.Describes ω C L) (sub : C' ⊆ C) : 𝓑.Describes ω C' L := ⟨sub.trans h.1, h.2⟩

theorem Describes.listed (h : 𝓑.Describes ω C L) : 𝓑.Listed L := ⟨ω, h.of_subset (empty_subset _)⟩

/-- The listed lines are L* and those that are not always local. -/
theorem Consistent.listed_iff (h : 𝓑.Consistent) : 𝓑.Listed L ↔ L = 𝓑.first ∨ ¬𝓑.AlwaysLocal (π.line L) := by
  refine ⟨fun ⟨ω, _, J, sub, card, lists⟩ => lists.imp_right (mt (· ω J sub card)), ?_⟩
  rintro (first | nonlocal)
  · obtain ⟨ω, sub⟩ := h.exists_matched ∅ (by simp)
    exact ⟨ω, sub, ∅, sub, by simp, .inl first⟩
  · simp only [AlwaysLocal, not_forall] at nonlocal
    obtain ⟨ω, J, sub, card, nonlocal⟩ := nonlocal
    exact ⟨ω, empty_subset _, J, sub, card, .inr nonlocal⟩

/-- **Lemma 13.2**, existence. -/
theorem Consistent.exists_describes (h : 𝓑.Consistent) (listed : 𝓑.Listed L) (few : C.card ≤ 3) :
    ∃ ω, 𝓑.Describes ω C L := by
  obtain ⟨ω₀, -, J, sub₀, card, lists⟩ := listed
  obtain ⟨ω, sub⟩ := h.exists_matched (J ∪ C) ((card_union_le _ _).trans (by omega))
  rw [union_subset_iff] at sub
  exact ⟨ω, sub.2, J, sub.1, card,
    (h.same_report (C := ∅) card (by simp) (by simpa using sub₀) (by simpa using sub.1) lists).1⟩

/-- **Lemma 13.2.** Two outcomes that describe an atom agree on it. Between them they involve 2 + 2 + 1 entries, and a
third outcome matches all five. This is why there are seven tables. -/
theorem Consistent.agree (h : 𝓑.Consistent) (one : C.card ≤ 1) (describes : 𝓑.Describes ω C L)
    (describes' : 𝓑.Describes ω' C L') (mem : α ∈ π.Γ L) (mem' : α ∈ π.Γ L') : 𝓑.Agree ω ω' C α := by
  obtain ⟨hC, J, hJ, card, lists⟩ := describes
  obtain ⟨hC', J', hJ', card', lists'⟩ := describes'
  obtain ⟨ω₃, sub⟩ := h.exists_matched (J ∪ J' ∪ C) (by have := card_union_le J J'; have := card_union_le (J ∪ J') C; omega)
  simp only [union_subset_iff] at sub
  have left := (h.same_report card one (union_subset hJ hC) (union_subset sub.1.1 sub.2) lists).2 α mem
  have right := (h.same_report card' one (union_subset hJ' hC') (union_subset sub.1.2 sub.2) lists').2 α mem'
  exact ⟨fun j hj => (left.reference j hj).trans (right.reference j hj).symm,
    fun c hc => (left.new c hc).trans (right.new c hc).symm⟩

/-- A zone of Z(E) can be seen in every outcome that describes the line and matches the right table. -/
theorem Consistent.mem_zones (h : 𝓑.Consistent) (atoms : E.atoms ⊆ π.Γ L) {z : Zone} (mem : z ∈ 𝓑.zones L E) :
    ∃ c, ∀ ω C, c ∈ C → 𝓑.Describes ω C L → z ∈ (𝓑.world ω).zones (𝓑.indices ω C) E := by
  obtain ⟨ω₀, c, describes₀, α, hα, j, hj, P, flips⟩ := mem
  refine ⟨c, fun ω C hc describes => ⟨α, hα, ?_⟩⟩
  have agree := h.agree (by simp) describes₀ (describes.of_subset (singleton_subset_iff.2 hc)) (atoms hα) (atoms hα)
  rw [indices, image_singleton, mem_union, mem_singleton] at hj
  rcases hj with hj | rfl
  · exact ⟨j, mem_union_left _ hj, P, (World.flipsIn_iff_of_profile_eq (agree.reference j hj) z P).1 flips⟩
  · exact ⟨_, mem_union_right _ (mem_image_of_mem _ hc), P,
      (World.flipsIn_iff_of_profile_eq (agree.new c (mem_singleton_self c)) z P).1 flips⟩

omit [Parameters] in
private theorem exists_two_zones {Z : Set Zone} (h : ∀ z ∈ Z, ∀ z' ∈ Z, Adjacent z z') :
    ∃ z, ∀ z' ∈ Z, z' = z ∨ z' = z + 1 := by
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z, mem⟩
  · simp
  by_cases left : ∃ y ∈ Z, z = y + 1
  · obtain ⟨y, hy, rfl⟩ := left
    refine ⟨y, fun z' mem' => ?_⟩
    have near := h _ hy z' mem'
    have near' := h _ mem z' mem'
    simp only [Adjacent, Fin.ext_iff] at near near' ⊢
    omega
  · exact ⟨z, fun z' mem' => (h z mem z' mem').imp Eq.symm (·.resolve_right fun e => left ⟨z', mem', e⟩)⟩

/-- **Lemma 13.3**, first part. Any two zones of an always local expression can be seen in one outcome, where it is local.
So it has at most two zones, and they are adjacent. -/
theorem Consistent.exists_cover (h : 𝓑.Consistent) (listed : 𝓑.Listed L) (atoms : E.atoms ⊆ π.Γ L) (level : E.level ≤ s)
    (always : 𝓑.AlwaysLocal E) : ∃ z, ∀ z' ∈ 𝓑.zones L E, z' = z ∨ z' = z + 1 := by
  refine exists_two_zones fun z mem z' mem' => ?_
  obtain ⟨c, seen⟩ := h.mem_zones atoms mem
  obtain ⟨c', seen'⟩ := h.mem_zones atoms mem'
  obtain ⟨ω, describes⟩ := h.exists_describes listed (C := {c, c'}) (card_le_two.trans (by omega))
  exact World.adjacent_of_not_split level (always ω _ describes.1 card_le_two E (mem_insert_self _ _))
    (seen ω _ (by simp) describes) (seen' ω _ (by simp) describes)

end Pool
end Superquadratic
