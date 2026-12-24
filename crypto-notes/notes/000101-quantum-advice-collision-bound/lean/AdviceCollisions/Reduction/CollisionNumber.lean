import AdviceCollisions.Amplitudes
import AdviceCollisions.Reduction.Runs

/-!
# Collisions that overlap (Section 3.2, Lemma 5.4, and Step 5 of Section 5.2)

Many runs may finish with the same stored pair, but only if their walks have met on the way, and those meetings are collisions
too. So `k` successful runs always need collision number `k`.

The paper counts edges and vertices in each component of the walks. We choose a first position for each value, so that the
collision number counts the other positions, and find one of those for each salt.
-/

noncomputable section
namespace AdviceCollisions
open Finset Shared.Quantum
variable {X V Block Short ι : Type}

/-! ## Tracing a position back to a salt -/

/-- A position is an edge or a salt, and `first v` is a chosen position with the value `v`. Going back from an edge to the chosen
position of its tail, again and again, spells `path` and ends at the salt `i`. -/
inductive TracesBack (first : V → (V × Block) ⊕ ι) (i : ι) : (path : List Block) → (V × Block) ⊕ ι → Prop
  | salt : TracesBack first i [] (.inr i)
  | edge {path : List Block} {v : V} (m : Block) :
    TracesBack first i path (first v) → TracesBack first i (m :: path) (.inl (v, m))

theorem TracesBack.unique {first : V → (V × Block) ⊕ ι} {i i' : ι} {path path' : List Block} {j : (V × Block) ⊕ ι}
    (h : TracesBack first i path j) (h' : TracesBack first i' path' j) : i = i' ∧ path = path' := by
  induction h generalizing path' with
  | salt => cases h'; exact ⟨rfl, rfl⟩
  | edge m _ ih => cases h' with | edge _ earlier => exact (ih earlier).imp_right (congrArg _)

/-- If two walks from a salt collide, then they use a position that repeats a value. The earliest one traces back to the salt. -/
theorem exists_repeat (first : V → (V × Block) ⊕ ι) {table : V × Block → Option V} {salt : ι → V} {i : ι} {m m' : List Block}
    {v : V} (different : m ≠ m') (left : walk table (salt i) m = some v) (right : walk table (salt i) m' = some v) :
    ∃ j path u, TracesBack first i path j ∧ Sum.elim table (some ∘ salt) j = some u ∧ j ≠ first u := by
  by_contra! chosen
  have follow {message path : List Block} {u : V} (start : TracesBack first i path (first u))
      (ends : walk table u message = some v) : TracesBack first i (message.reverse ++ path) (first v) := by
    induction message generalizing path u with
    | nil => exact Option.some.inj ends ▸ start
    | cons block rest ih =>
      obtain ⟨next, edge, ends⟩ := Option.bind_eq_some_iff.1 ends
      simpa using ih (chosen _ _ next (start.edge block) edge ▸ start.edge block) ends
  have start : TracesBack first i [] (first (salt i)) := chosen _ _ (salt i) .salt rfl ▸ TracesBack.salt
  exact different (by simpa using ((follow start left).unique (follow start right)).2)

/-! ## Counting -/

section Counting
variable [Fintype X] [Fintype V] [DecidableEq V] [Fintype Block] [Fintype ι]

/-- The collision number counts the positions that repeat a value. -/
theorem card_le_collisionNumber_of_repeats {f : X → Option V} {first : V → X} (holds : ∀ j v, f j = some v → f (first v) = some v)
    {position : ι → X} (injective : position.Injective) (repeats : ∀ i, ∃ v, position i ≠ first v ∧ f (position i) = some v) :
    Fintype.card ι ≤ collisionNumber f := by
  classical
  have others (v : V) :
      ((univ.filter fun j => f j = some v).erase (first v)).card = (univ.filter fun j => f j = some v).card - 1 := by
    rcases (univ.filter fun j => f j = some v).eq_empty_or_nonempty with empty | ⟨j, mem⟩
    · simp [empty]
    · exact card_erase_of_mem (mem_filter.2 ⟨mem_univ _, holds j v (mem_filter.1 mem).2⟩)
  calc Fintype.card ι ≤ (univ.biUnion fun v => (univ.filter fun j => f j = some v).erase (first v)).card :=
        card_le_card_of_injOn position (fun i _ => by simpa [and_comm] using repeats i) fun _ _ _ _ eq => injective eq
    _ ≤ collisionNumber f := card_biUnion_le.trans (sum_le_sum fun v _ => (others v).le)

/-- **Lemma 5.4.** If a table shows a collision for each of `k` salts, then the table and the salts together have collision
number at least `k`, however the collisions overlap. -/
theorem card_le_collisionNumber {table : V × Block → Option V} {salt : ι → V}
    (collide : ∀ i, ∃ m m' v, m ≠ m' ∧ walk table (salt i) m = some v ∧ walk table (salt i) m' = some v) :
    Fintype.card ι ≤ collisionNumber (Sum.elim table (some ∘ salt)) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp
  choose m m' v different left right using collide
  choose position path u traces value repeats using fun i =>
    exists_repeat (fun v => (Sum.elim table (some ∘ salt)).invFun (some v)) (different i) (left i) (right i)
  exact card_le_collisionNumber_of_repeats (fun j _ eq => Function.invFun_eq ⟨j, eq⟩) (position := position)
    (fun i i' eq => ((traces i).unique (eq ▸ traces i')).1) fun i => ⟨u i, repeats i, value i⟩

end Counting

/-! ## The runs need collisions -/

variable {S T L k : ℕ}

theorem walk_tableOf (shorten : Block → Short) (f : Position V Short L k → Option V) (v : V) (message : List Block) :
    walk (tableOf shorten f) v message = walk (tableOf id f) v (message.map shorten) := by
  rw [walk, walk, List.foldlM_map]
  rfl

variable [Fintype V] [DecidableEq V] [AddCommGroup V] [Fintype Block] [DecidableEq Block] (A : Adversary V Block S T)

theorem Adversary.exists_of_effect_ne_zero {H : V × Block → V} {salt : V} {accept : List Block × List Block → Prop}
    (ne : A.effect H salt accept ≠ 0) : ∃ messages, accept messages := by
  by_contra! rejects
  exact ne (by simp [effect, proj, rejects])

/-- **Step 5.** The product of `k` runs is zero unless the input has collision number at least `k`. -/
theorem Adversary.runs_eq_zero [Fintype Short] (shorten : Block → Short) (filler : V × Block → V) (tag : Short → Bool)
    {f : Position V Short L k → Option V} (few : collisionNumber f < k) : A.runs shorten filler tag f = 0 := by
  by_contra ne
  have each (i : Fin k) :
      ∃ salt messages, f (.inr i) = some salt ∧ Shows T (tableOf shorten f) (tag ∘ shorten) salt messages := by
    have factor : (f (.inr i)).elim 0 (A.run (tableOf shorten f) filler (tag ∘ shorten)) ≠ 0 := fun zero =>
      ne (List.prod_eq_zero (List.mem_ofFn.2 ⟨i, zero⟩))
    match f (.inr i), factor with
    | none, factor => exact absurd rfl factor
    | some salt, factor => exact let ⟨messages, shows⟩ := A.exists_of_effect_ne_zero factor; ⟨salt, messages, rfl, shows⟩
  choose salt messages written shows using each
  refine few.not_ge ?_
  calc k = Fintype.card (Fin k) := (Fintype.card_fin k).symm
    _ ≤ collisionNumber (Sum.elim (tableOf id f) (some ∘ salt)) := card_le_collisionNumber fun i => by
        obtain ⟨v, left, right⟩ := (shows i).same_end
        rw [walk_tableOf] at left right
        exact ⟨_, _, v, fun eq => (shows i).different (by simpa using congrArg (List.map tag) eq), left, right⟩
    _ ≤ collisionNumber f := collisionNumber_le (Sum.map Prod.fst id) fun
        | .inl x, _, eq =>
          let ⟨i, cell⟩ := Fin.exists_eq_some_of_findSome?_eq_some (f := fun i => f (.inl (x, i))) eq
          ⟨.inl (x, i), cell, rfl⟩
        | .inr i, _, eq => ⟨.inr i, (written i).trans eq, rfl⟩

end AdviceCollisions
