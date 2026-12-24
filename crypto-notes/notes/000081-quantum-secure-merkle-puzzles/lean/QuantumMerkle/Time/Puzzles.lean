import QuantumMerkle.Time.Efficient
import QuantumMerkle.Time.Wagner

/-!
# The cost of making and of solving a puzzle

Once its entries have been read, `Make` takes two queries and polylogarithmic time. Once its table has been read,
`Solve` takes `k m + 1` queries and time about `m`. It always asks for `k m` tags and one key, and ignores the answers that
it does not need.

In the proofs, each function that prepares a query or a result is followed by the proof that it is local.
-/

noncomputable section
namespace QuantumMerkle.Time
open Complexity.WordRAM

theorem about_limit : About Size.limit fun p => 2 ^ p.ℓ := ⟨_, Known.self.k, fun _ => (mul_comm ..).le⟩

/-- One call for each position. -/
theorem Batched.table {α β X : Size → Type} [∀ p, Probe (α p)] [∀ p, Probe (β p)] [∀ p, Probe (X p)] {Q : Size → ℕ}
    {f : ∀ p, (X p → Entry p.ℓ) → α p → β p} (h : Batched Q (fun _ => 1) f) :
    Batched (fun p => p.limit * Q p) (fun p => 2 ^ p.ℓ) fun p H (x : p.Position → α p) q => f p H (x q) :=
  (((h.array Known.self.limit).on (fun p (x : p.Position → α p) i => x (p.nthPosition i)) ⟨fun hp => hp.toArray⟩).finish
    (fun p z q => z.2 (p.nthPosition.symm q)) ⟨fun hp hz => hp.ofArray hz.snd⟩).mono (fun _ => le_rfl)
    (about_limit.mono (by simp)) (by simp)

/-- One call for each leaf. -/
theorem Batched.leaves {α β X : Size → Type} [∀ p, Probe (α p)] [∀ p, Probe (β p)] [∀ p, Probe (X p)] {Q T : Size → ℕ}
    {f : ∀ p, (X p → Entry p.ℓ) → α p → β p} (h : Batched Q T f) :
    Batched (fun p => leaves p.ℓ * Q p) T fun p H (x : Fin (leaves p.ℓ) → α p) j => f p H (x j) :=
  (h.array Known.self.k.quick).mono (fun _ => le_rfl) ⟨_, Known.self.k, fun _ => (mul_comm ..).le⟩

/-! ## Make -/

/-- The puzzle and the key that belong to a tuple with its entries. -/
theorem batched_make : Batched (fun _ => 2) (fun _ => 1) fun p H (z : Option p.Position × p.Candidate) =>
    ((p.setup.targetsOf z.2, H (Setup.Point.tag z.1 z.2)), H (.key z.1 z.2)) :=
  have query := Batched.query (X := fun p => p.setup.Point)
  ((Batched.pure (fun p (z : Option p.Position × p.Candidate) => p.setup.targetsOf z.2)
    ⟨fun hp hz => hp.targetsOf hz.snd⟩).pair
    (query.on (fun _ z => .tag z.1 z.2) ⟨fun hp hz => hp.tagPoint hz.fst hz.snd⟩)).pair
    (query.on (fun _ z => .key z.1 z.2) ⟨fun hp hz => hp.keyPoint hz.fst hz.snd⟩)

/-! ## Solve -/

/-- The element of a list that has exactly one. -/
def only {α : Type} (l : List α) : Option α := if l.length = 1 then l.head? else none

/-- Searching a list is searching an array that it has been copied into. -/
theorem only_filter {α : Type} {n : ℕ} (l : List α) (le : l.length ≤ n) (good : α → Bool) (blank : α) :
    only (l.filter good) = (only ((List.finRange n).filter fun e => good (l[e.val]?.getD blank) && e.val < l.length)).map
      fun e => l[e.val]?.getD blank := by
  have copy : ((List.finRange n).filter (·.val < l.length)).map (fun e => l[e.val]?.getD blank) = l := by
    have indices : ((List.finRange n).map Fin.val).filter (· < l.length) = List.range l.length := by
      rw [List.map_coe_finRange_eq_range, ← List.Ico.zero_bot, List.Ico.filter_lt_of_ge le, List.Ico.zero_bot]
    have := congrArg (List.map fun e => l[e]?.getD blank) indices
    rw [List.filter_map, List.map_map] at this
    exact this.trans (List.ext_getElem (by simp) fun e _ lt => by simp [lt])
  conv_lhs => rw [← copy]
  simp only [only, List.filter_map, List.filter_filter, List.length_map, List.head?_map, Function.comp_def,
    apply_ite (Option.map _), Option.map_none]

namespace Size
variable (p : Size) (F : p.setup.Table (depth p.ℓ)) (s : Targets p.setup.Label (depth p.ℓ))

/-- The solutions, or none of them if some list is too long. -/
def solutions : p.ShortList (depth p.ℓ) := (p.wagner F s).getD ⟨[], Nat.zero_le _⟩

theorem solutions_spec (short : ¬p.setup.Overflows F s) :
    (p.solutions F s).1.Nodup ∧ (p.solutions F s).1.toFinset = p.setup.list F s := by
  have spec := p.wagner_spec F s
  rw [solutions]
  revert spec
  rcases p.wagner F s with _ | l
  exacts [fun overflows => absurd overflows short, And.right]

theorem solve_eq (H : p.setup.Point → Entry p.ℓ) (i : Option p.Position) (tag : Entry p.ℓ) :
    p.setup.solve H i F (s, tag) = (only ((p.solutions F s).1.filter fun z => H (.tag i (p.setup.restrict F z)) = tag)).map
      fun z => H (.key i (p.setup.restrict F z)) := by
  have spec := p.wagner_spec F s
  rw [Setup.solve, solutions]
  revert spec
  rcases p.wagner F s with _ | l
  · exact fun overflows => ite_eq_left overflows
  rintro ⟨short, nodup, list⟩
  have perm := List.toFinset_toList (nodup.filter fun z => H (.tag i (p.setup.restrict F z)) = tag)
  simp only [List.toFinset_filter, list, decide_eq_true_eq] at perm
  rw [ite_eq_right short, Option.getD_some]
  split
  next z one => rw [List.perm_singleton.1 (perm.symm.trans (.of_eq one))]; rfl
  next many => rw [only, ite_eq_right fun one => (List.length_eq_one_iff.1 (perm.length_eq.trans one)).elim many]; rfl

/-- The name of a puzzle, its table and the puzzle. -/
abbrev Task : Type := Option p.Position × p.setup.Table (depth p.ℓ) × p.setup.Puzzle

/-- A task, with the number of its solutions and an array of them. -/
abbrev Listed : Type := p.Task × ℕ × (Fin p.limit → p.Tuple)

/-- The solutions of a task. -/
abbrev Task.solutions {p : Size} (x : p.Task) : List p.Tuple := (p.solutions x.2.1 x.2.2.1).1

end Size

/-- Wagner's algorithm, with its result as a length and an array. -/
theorem batched_solutions {X : Size → Type} [∀ p, Probe (X p)] : Batched (X := X) (fun _ => 0) (fun p => 2 ^ p.ℓ)
    fun p _ (x : p.Task) => (x.solutions.length, fun e : Fin p.limit => x.solutions[e.val]?.getD fun _ => 0) := by
  refine .compute (fun p (x : p.Task) => (x.solutions.length, fun e : ℕ => x.solutions[e]?))
    (fun p d => (d.1, fun e : Fin p.limit => (d.2 e).getD fun _ => 0)) (fun _ => Nat.two_pow_pos _) ?_ ?_
  · intro Γ _ p x hp hx
    have solutions : Fast (fun a => (p a).limit) fun a => (p a).solutions (x a).2.1 (x a).2.2.1 :=
      .optionGetD ((hp.wagner hx.snd.fst hx.snd.snd.fst).mono fun _ => Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
        (.subtypeMk .nil)
    exact (solutions.subtypeVal.index fun _ => (Size.solutions ..).2).within (about_limit.within hp)
  · have hp : Known fun z : Σ p : Size, ℕ × (ℕ → Option p.Tuple) => z.1 := Known.self.weaken
    exact .pair (.scalar (by fast))
      (.lam hp.limit (.ofArray hp.weaken.k.quick (.optionGetD (by fast) (hp.weaken.k.array hp.weaken.weaken.zero))))

/-- Finding the only marked index. -/
theorem batched_only : Batched (X := fun p => p.setup.Point) (fun _ => 0) (fun p => 2 ^ p.ℓ)
    fun p _ (marked : Fin p.limit → Bool) => only ((List.finRange p.limit).filter marked) := by
  refine .slower (.compute (fun p (marked : Fin p.limit → Bool) => only ((List.finRange p.limit).filter marked))
    (fun _ e => e) (fun _ => by positivity) (fun {_ _ _ marked} hp hmarked => ?_) (.ofOption quick_var)) about_limit
  have found := (fast_finRange hp.limit).filter (p := marked) (fast_of_quick hmarked.entry.quick.restrict) (by simp)
  exact .ite (.eq (found.length fun _ => (List.length_filter_le ..).trans (by simp)) (.const 1)) found.head? .none

/-- `Solve` lists the solutions, asks for their tags, finds the right one and asks for its key. -/
theorem batched_solve :
    Batched (fun p => p.limit + 1) (fun p => 2 ^ p.ℓ) fun p H (x : p.Task) => p.setup.solve H x.1 x.2.1 x.2.2 := by
  have query := Batched.query (X := fun p => p.setup.Point)
  have tags := (query.array Known.self.limit).on (γ := Size.Listed)
    (fun p ((i, F, _), _, tuples) e => .tag i (p.setup.restrict F (tuples e)))
    ⟨fun hp hz => .lam hp.limit (hp.weaken.tagPoint hz.fst.fst.weaken
      (hz.fst.snd.fst.weaken.restrict hp.weaken.k.quick hz.snd.snd.entry))⟩
  have found := (tags.slower (about_limit.mono (by simp))).bind (batched_only.on
    (fun _ (((_, _, _, tag), count, _), tags) e => tags e = tag && e.val < count)
    ⟨fun hp hz => .lam hp.limit (.scalar (.and (.decide (hz.snd.entry.eq hp.weaken.entryBits hz.fst.fst.snd.snd.snd.weaken))
      (.decide (.ltNat quick_var.finVal hz.fst.snd.fst.weaken.quick))))⟩)
  have key := query.on (γ := fun p => p.Listed × Option (Fin p.limit))
    (fun p (((i, F, _), _, tuples), found) => .key i (p.setup.restrict F (tuples (found.getD ⟨0, by positivity⟩))))
    ⟨fun hp hz => hp.keyPoint hz.fst.fst.fst (hz.fst.fst.snd.fst.restrict hp.k.quick
      (hz.fst.snd.snd.app (hz.snd.getD (.scalar (Fast.const 0).finMk)).quick))⟩
  have result := key.finish (fun _ ((_, found), key) => if found = none then none else some key)
    ⟨fun _ hz => .ite hz.fst.snd.eq_none .none hz.snd.some⟩
  refine (batched_solutions.bind (found.bind (result.slower (.of_le fun _ => Nat.two_pow_pos _)))).mono (by simp) .refl ?_
  rintro p H ⟨i, F, s, tag⟩
  dsimp only [Size.Task.solutions]
  rw [p.solve_eq, only_filter _ (p.solutions F s).2 _ fun _ => 0]
  generalize only (α := Fin p.limit) _ = e
  cases e <;> rfl

end QuantumMerkle.Time
