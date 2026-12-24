import OneWayActions.Background.Masses
import Shared.Cryptography.Ideal.Simulation

/-!
# Tables of random strings

All the randomness of the oracle is in one table, whose entries are independent random strings: the encodings, and the
strings that set the thresholds of votes. The table is infinite, but any one experiment depends on finitely many entries. So
we only ever draw finitely many of them, and keep the rest fixed.

The paper draws the encodings as a uniform injection. Here they are independent, and we condition on the table being
*proper*, that is, on their being distinct.
-/

noncomputable section
namespace OneWayActions
open Cryptography Classical

/-- The entries of a table. -/
class Entries (I : Type) where
  /-- The length of the string in an entry. -/
  width : I → ℕ
  /-- Entries that hold encodings can also be found from their contents. -/
  IsEncoding : I → Prop

export Entries (width IsEncoding)

/-- A table has a string in every entry. -/
abbrev Table (I : Type) : Type := I → List Bool

variable {I : Type} [Entries I]

/-- A table is *valid* if every string has the right length. -/
def Table.Valid (F : Table I) : Prop := ∀ i, (F i).length = width i

/-- It is *proper* if, in addition, no two encodings are the same. -/
structure Table.Proper (F : Table I) : Prop where
  valid : F.Valid
  injective : ∀ i j, IsEncoding i → IsEncoding j → F i = F j → i = j

/-- The table of zeros. -/
def blank : Table I := fun i => List.replicate (width i) false

theorem valid_blank : (blank : Table I).Valid := fun _ => List.length_replicate

/-! ## Drawing entries -/

/-- A uniform string of `n` bits. -/
def randomString (n : ℕ) : Law (List Bool) := law (List.ofFn : (Fin n → Bool) → List Bool)

theorem mass_randomString (n : ℕ) (y : List Bool) : (randomString n).mass y = if y.length = n then 1 / 2 ^ n else 0 := by
  split_ifs with length
  · obtain ⟨x, rfl⟩ : ∃ x : Fin n → Bool, List.ofFn x = y := by
      subst length
      exact ⟨y.get, y.ofFn_get⟩
    rw [randomString, law, Law.mass_map_of_injective _ List.ofFn_injective, mass_unif]
    simp
  · exact (unif (Fin n → Bool)).pr_eq_zero (E := fun x => List.ofFn x = y) fun x eq => length (eq ▸ List.length_ofFn)

@[simp] theorem mem_support_randomString {n : ℕ} {y : List Bool} : y ∈ (randomString n).support ↔ y.length = n := by
  simp [Law.mem_support, mass_randomString]

/-- The table `F₀` with fresh random strings in the entries `U`. -/
def redraw (U : Finset I) (F₀ : Table I) : Law (Table I) :=
  (Law.pi fun i : U => randomString (width i.1)).map (Function.updateFinset F₀ U)

variable {U : Finset I} {F₀ F : Table I}

theorem mem_support_redraw :
    F ∈ (redraw U F₀).support ↔ (∀ i ∈ U, (F i).length = width i) ∧ ∀ i ∉ U, F i = F₀ i := by
  simp only [redraw, Law.mem_support_map, Law.mem_support_pi, mem_support_randomString, Function.updateFinset_def]
  constructor
  · rintro ⟨x, lengths, rfl⟩
    exact ⟨fun i mem => by simpa only [dite_eq_left mem] using lengths ⟨i, mem⟩, fun i notMem => dite_eq_right notMem⟩
  · rintro ⟨lengths, fixed⟩
    refine ⟨fun i => F i, fun i => lengths i i.2, funext fun i => ?_⟩
    by_cases mem : i ∈ U
    · exact dite_eq_left mem
    · exact (dite_eq_right mem).trans (fixed i mem).symm

/-- A valid table may be drawn again, so whatever holds of it has positive probability. -/
theorem Table.Valid.pr_pos (valid : F₀.Valid) {E : Table I → Prop} (holds : E F₀) : 0 < (redraw U F₀).pr E :=
  Law.pr_pos_iff.2 ⟨F₀, mem_support_redraw.2 ⟨fun i _ => valid i, fun _ _ => rfl⟩, holds⟩

theorem Table.Valid.redraw (valid : F₀.Valid) (h : F ∈ (redraw U F₀).support) : F.Valid := fun i => by
  obtain ⟨lengths, fixed⟩ := mem_support_redraw.1 h
  by_cases mem : i ∈ U
  · exact lengths i mem
  · rw [fixed i mem, valid i]

theorem redraw_congr (h : ∀ i ∉ U, F i = F₀ i) : redraw U F = redraw U F₀ :=
  Law.map_congr _ fun x => funext fun i => by by_cases mem : i ∈ U <;> simp [Function.updateFinset, mem, h]

/-- The entries are independent. -/
theorem pr_redraw_forall {K : Finset I} (sub : K ⊆ U) (E : I → List Bool → Prop) :
    ((redraw U F₀).pr fun F => ∀ i ∈ K, E i (F i)) = ∏ i ∈ K, (randomString (width i)).pr (E i) := by
  rw [← Finset.prod_subtype_of_mem (fun i => (randomString (width i)).pr (E i)) (p := (· ∈ U)) fun _ mem => sub mem,
    ← Law.pr_pi_forall_mem (fun i : U => randomString (width i.1)) _ fun i => E i.1, redraw, Law.pr_map]
  refine Law.pr_congr _ fun x => ⟨fun h i mem => ?_, fun h i mem => ?_⟩
  · simpa only [Function.updateFinset, dite_eq_left i.2] using h i (Finset.mem_subtype.1 mem)
  · simpa only [Function.updateFinset, dite_eq_left (sub mem)] using h ⟨i, sub mem⟩ (Finset.mem_subtype.2 mem)

theorem pr_redraw_apply {i : I} (mem : i ∈ U) (E : List Bool → Prop) :
    ((redraw U F₀).pr fun F => E (F i)) = (randomString (width i)).pr E := by
  simpa using pr_redraw_forall (F₀ := F₀) (Finset.singleton_subset_iff.2 mem) fun _ => E

/-- The probability that the entries `K` hold given strings of the right lengths. -/
theorem pr_redraw_agree {K : Finset I} (sub : K ⊆ U) (lengths : ∀ i ∈ K, (F i).length = width i) :
    ((redraw U F₀).pr fun G => ∀ i ∈ K, G i = F i) = ∏ i ∈ K, 1 / 2 ^ width i :=
  (pr_redraw_forall sub fun i y => y = F i).trans <|
    Finset.prod_congr rfl fun i mem => (mass_randomString _ _).trans (ite_eq_left (lengths i mem))

/-- All the tables that can occur are equally likely. -/
theorem mass_redraw (mem : F ∈ (redraw U F₀).support) : (redraw U F₀).mass F = ∏ i ∈ U, 1 / 2 ^ width i := by
  obtain ⟨lengths, fixed⟩ := mem_support_redraw.1 mem
  rw [← pr_redraw_agree (F₀ := F₀) Finset.Subset.rfl lengths]
  refine Law.pr_congr_support _ fun G possible => ⟨fun eq i _ => congrFun eq i, fun same => funext fun i => ?_⟩
  by_cases drawn : i ∈ U
  · exact same i drawn
  · rw [fixed i drawn, (mem_support_redraw.1 possible).2 i drawn]

/-- The entries can be drawn in two stages. -/
theorem redraw_bind_redraw (U U' : Finset I) (F₀ : Table I) : (redraw U F₀).bind (redraw U') = redraw (U ∪ U') F₀ := by
  -- Draw all the entries twice. Keep the second string for those in `U'`, and the first for the others.
  let μ (i : ↥(U ∪ U')) := randomString (width i.1)
  have part {K : Finset I} (sub : K ⊆ U ∪ U') :
      (Law.pi fun i : K => randomString (width i.1)) = (Law.pi μ).map fun x i => x ⟨i.1, sub i.2⟩ :=
    (Law.pi_map_comp μ (e := fun i : K => ⟨i.1, sub i.2⟩) fun _ _ eq => Subtype.ext (Subtype.mk.inj eq)).symm
  conv_rhs => rw [redraw, ← Law.pi_resample μ (·.1 ∈ U')]
  unfold redraw
  simp only [part Finset.subset_union_left, part Finset.subset_union_right, Law.map_map, Law.map_bind, Law.bind_map]
  refine Law.bind_congr _ fun x => Law.map_congr _ fun y => funext fun i => ?_
  by_cases second : i ∈ U' <;> by_cases first : i ∈ U <;> simp [Function.updateFinset, first, second]

/-- Drawing one entry once more changes nothing. -/
theorem ex_redraw_update {i : I} (mem : i ∈ U) (φ : Table I → ℝ) :
    (redraw U F₀).ex φ = (redraw U F₀).ex fun F => (randomString (width i)).ex fun y => φ (Function.update F i y) := by
  simp only [redraw, Law.ex_map]
  refine (Law.ex_pi_update (fun i : U => randomString (width i.1)) ⟨i, mem⟩ _).trans ?_
  refine Law.ex_congr _ fun x => Law.ex_congr _ fun y => congrArg φ (funext fun j => ?_)
  by_cases same : j = i
  · subst same
    simp [Function.updateFinset, mem]
  · simp [Function.updateFinset, same]

theorem pr_redraw_update {i : I} (mem : i ∈ U) (E : Table I → Prop) :
    (redraw U F₀).pr E = (redraw U F₀).ex fun F => (randomString (width i)).pr fun y => E (Function.update F i y) :=
  ex_redraw_update mem _

/-- Given some of the entries, the others are still fresh. -/
theorem redraw_cond (valid : F₀.Valid) (K : I → Prop) :
    ((redraw U F₀).cond fun F => ∀ i, K i → F i = F₀ i) = redraw (U.filter fun i => ¬K i) F₀ := by
  have pos : 0 < (redraw U F₀).pr fun F => ∀ i, K i → F i = F₀ i := valid.pr_pos fun _ _ => rfl
  refine law_eq_of_flat (c := (∏ i ∈ U, 1 / 2 ^ width i) / (redraw U F₀).pr fun F => ∀ i, K i → F i = F₀ i)
    (fun F mem => ?_) (fun _ => mass_redraw) (Finset.ext fun F => ?_)
  · obtain ⟨mem, same⟩ := (Law.mem_support_cond pos).1 mem
    rw [Law.mass_cond pos, ite_eq_left same, mass_redraw mem]
  · have lengths : ∀ i, (F₀ i).length = width i := valid
    simp only [Law.mem_support_cond pos, mem_support_redraw, Finset.mem_filter]
    grind

/-- A bound on the probability that a given string is one of the encodings in `U`. -/
def density (U : Finset I) : ℝ := ∑ i ∈ U with IsEncoding i, 1 / 2 ^ width i

theorem density_nonneg (U : Finset I) : 0 ≤ density U := Finset.sum_nonneg fun _ _ => by positivity

/-! ## Looking things up

These are the *basic queries* of Section 5.2. The paper's `Fwd` and `H` both read an entry, and its `Inv` inverts.
-/

/-- A question about the table. -/
inductive Lookup (I : Type)
  | read (i : I)
  | invert (y : List Bool)

/-- The entries that a lookup reveals. -/
def Lookup.Hits (F : Table I) : Lookup I → I → Prop
  | .read j, i => i = j
  | .invert y, i => IsEncoding i ∧ F i = y

/-- The reply to a lookup is the part of the table that it hits. -/
def Table.reply (F : Table I) (x : Lookup I) : I → Option (List Bool) := fun i => if x.Hits F i then some (F i) else none

theorem Lookup.hits_congr {F G : Table I} (x : Lookup I) {i : I} (same : F i = G i) : x.Hits F i ↔ x.Hits G i := by
  cases x <;> simp [Hits, same]

/-- Two tables give the same reply if they agree on whatever the lookup hits in either of them. -/
theorem reply_eq_iff {F G : Table I} {x : Lookup I} : F.reply x = G.reply x ↔ ∀ i, x.Hits F i ∨ x.Hits G i → F i = G i := by
  refine funext_iff.trans (forall_congr' fun i => ?_)
  have same : F i = G i → (x.Hits F i ↔ x.Hits G i) := x.hits_congr
  by_cases inF : x.Hits F i <;> by_cases inG : x.Hits G i <;> simp_all [Table.reply]

/-- An algorithm that makes lookups. -/
abbrev TableAlg (I α : Type) : Type := QueryAlg (Lookup I) (I → Option (List Bool)) α

end OneWayActions
