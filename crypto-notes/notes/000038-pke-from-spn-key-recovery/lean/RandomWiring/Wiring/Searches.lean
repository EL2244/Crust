import RandomWiring.Wiring.Addresses

/-!
# Searches

We condition on a small part of the wiring, the *seed*, which will be a double path. A *search* is a set of addresses
that start at the seed and contains the beginnings of its members. Following it reveals a part of the wiring, and leaves
the rest uniform.

Three words have another meaning here than in the paper. The *initial* columns are those of the seed, and not those
of the whole gadgets. *Isolated* is said of a single address. A *forest* is a search all of whose addresses are
isolated.
-/

noncomputable section
namespace RandomWiring.Exploration
open Finset Address

variable {a h : ℕ}

/-- The *initial* columns, and those of their ports whose partners are known from the start. -/
structure Seed (a h : ℕ) where
  columns : Finset (Fin h)
  ports : Finset (Socket a h)
  column_mem : ∀ x ∈ ports, x.1 ∈ columns

/-- The ports that are revealed by following the addresses in `S`. -/
def known (W : Wiring a h) (S : Finset (Address a h)) : Finset (Socket a h) :=
  S.biUnion fun α => {α.departure W, α.arrival W}

/-- The addresses in `S` lead to the same ports in both wirings. -/
abbrev SameOn (S : Finset (Address a h)) (W W' : Wiring a h) : Prop := Set.EqOn (arrival W') (arrival W) S

variable {S S' : Finset (Address a h)} {W W' W₀ : Wiring a h} {α β : Address a h} {K : Finset (Socket a h)}

theorem mem_known {x : Socket a h} : x ∈ known W S ↔ ∃ α ∈ S, x = α.departure W ∨ x = α.arrival W := by
  simp only [known, mem_biUnion, mem_insert, mem_singleton]

theorem card_known_le (W : Wiring a h) (S : Finset (Address a h)) : #(known W S) ≤ #S * 2 :=
  card_biUnion_le_card_mul _ _ _ fun _ _ => card_le_two

theorem known_union (W : Wiring a h) (S S' : Finset (Address a h)) : known W (S ∪ S') = known W S ∪ known W S' :=
  union_biUnion

theorem known_insert (W : Wiring a h) (α : Address a h) (S : Finset (Address a h)) :
    known W (insert α S) = {α.departure W, α.arrival W} ∪ known W S :=
  biUnion_insert

theorem mateClosed_known (W : Wiring a h) (S : Finset (Address a h)) : MateClosed W (known W S) := fun x mem => by
  obtain ⟨α, mem, pair⟩ := mem_biUnion.1 mem
  exact mem_biUnion.2 ⟨α, mem, mateClosed_pair W _ pair⟩

theorem SameOn.column_eq (same : SameOn S W W') (mem : α ∈ S) : α.column W' = α.column W :=
  congrArg Prod.fst (same mem)

theorem SameOn.departure_eq (same : SameOn S W W') (mem : α ∈ S) (s : Step a) :
    (α.step s).departure W' = (α.step s).departure W := by
  rw [departure_step, departure_step, same.column_eq mem, same mem]

namespace Seed
variable (B : Seed a h)

/-- The address starts at a free port of an initial column. -/
def Starts (α : Address a h) : Prop := α.start.1 ∈ B.columns ∧ α.start ∉ B.ports

structure IsSearch (S : Finset (Address a h)) : Prop where
  starts : ∀ α ∈ S, B.Starts α
  parent : ∀ (α : Address a h) s, α.step s ∈ S → α ∈ S

/-- The column of `α` is not initial, and no other address in `S` leads to it. -/
def Isolated (S : Finset (Address a h)) (W : Wiring a h) (α : Address a h) : Prop :=
  α.column W ∉ B.columns ∧ ∀ β ∈ S, β.column W = α.column W → β = α

/-- The addresses in `S` lead to distinct new columns. -/
def IsForest (S : Finset (Address a h)) (W : Wiring a h) : Prop := ∀ α ∈ S, B.Isolated S W α

/-- All addresses from the seed with at most `R` steps. -/
def ball (R : ℕ) : Finset (Address a h) := grow univ (((B.columns ×ˢ univ) \ B.ports).image root) R

variable {B}

theorem Starts.straight (starts : B.Starts α) (ω : List (Fin a)) : B.Starts (α.straight ω) := by
  rwa [Starts, start_straight]

theorem mem_ball {R : ℕ} : α ∈ B.ball R ↔ B.Starts α ∧ α.length ≤ R := by
  have roots (x : Socket a h) : root x ∈ ((B.columns ×ˢ univ) \ B.ports).image root ↔ B.Starts (root x) := by
    simp only [mem_image, root.injEq, exists_eq_right, mem_sdiff, mem_product, mem_univ, and_true, Starts, start]
  induction R generalizing α with
  | zero => cases α <;> simp only [ball, grow, roots] <;> simp [length]
  | succ R ih =>
    rw [ball, grow, mem_union, mem_biUnion]
    cases α with
    | root x => rw [roots]; simp [length]
    | step α s =>
      refine Iff.trans ?_ ((ih (α := α)).trans (and_congr_right' Nat.succ_le_succ_iff.symm))
      simp only [mem_image, reduceCtorEq, and_false, exists_false, false_or, mem_univ, true_and, step.injEq,
        exists_eq_right, ball]

theorem isSearch_ball (R : ℕ) : B.IsSearch (B.ball R) where
  starts _ mem := (mem_ball.1 mem).1
  parent _ _ mem := mem_ball.2 ⟨(mem_ball.1 mem).1, Nat.le_of_succ_le (mem_ball.1 mem).2⟩

theorem card_ball_le (two_le : 2 ≤ a) (R : ℕ) : #(B.ball R) ≤ 2 * (#B.columns * (a + a)) * (2 * a - 1) ^ R := by
  refine (card_grow_le (b := 2 * a - 1) (by simp; omega) (by omega) _ R).trans ?_
  gcongr
  exact card_image_le.trans ((card_le_card sdiff_subset).trans (by simp))

theorem Isolated.mono (isolated : B.Isolated S' W α) (subset : S ⊆ S') : B.Isolated S W α :=
  ⟨isolated.1, fun β mem => isolated.2 β (subset mem)⟩

theorem IsForest.mono (forest : B.IsForest S' W) (subset : S ⊆ S') : B.IsForest S W :=
  fun α mem => (forest α (subset mem)).mono subset

theorem Isolated.of_sameOn (isolated : B.Isolated S W α) (same : SameOn S' W W') (subset : S ⊆ S') (mem : α ∈ S') :
    B.Isolated S W' α := by
  rw [Isolated, same.column_eq mem]
  exact ⟨isolated.1, fun β mem => same.column_eq (subset mem) ▸ isolated.2 β mem⟩

namespace IsSearch

theorem union (search : B.IsSearch S) (search' : B.IsSearch S') : B.IsSearch (S ∪ S') where
  starts α mem := (mem_union.1 mem).elim (search.starts α) (search'.starts α)
  parent α s mem := mem_union.2 ((mem_union.1 mem).imp (search.parent α s) (search'.parent α s))

/-- A search can be continued straight on from some of its addresses. -/
theorem union_onward (search : B.IsSearch S) {A : Finset (Address a h)} (subset : A ⊆ S) (t : ℕ) :
    B.IsSearch (S ∪ onward A t) where
  starts β mem := (mem_union.1 mem).elim (search.starts β) fun mem => by
    obtain ⟨α, base, ω, -, rfl⟩ := mem_onward.1 mem
    exact (search.starts α (subset base)).straight ω
  parent β s mem := (mem_union.1 mem).elim (fun mem => mem_union_left _ (search.parent β s mem)) fun mem => by
    obtain ⟨α, mem, ω, short, eq⟩ := mem_onward.1 mem
    obtain rfl | ⟨ω, j, rfl⟩ := ω.eq_nil_or_concat'
    · exact mem_union_left _ (search.parent β s (eq ▸ subset mem))
    rw [straight_concat] at eq
    rw [List.length_append] at short
    exact mem_union_right _ (mem_onward.2 ⟨α, mem, ω, by omega, (step.inj eq).1⟩)

/-- A search can be carried out one address at a time. -/
@[elab_as_elim]
theorem induction {motive : Finset (Address a h) → Prop} (search : B.IsSearch S) (empty : motive ∅)
    (next : ∀ S α, B.IsSearch S → B.IsSearch (insert α S) → α ∉ S → motive S → motive (insert α S)) : motive S := by
  refine Finset.induction_on_max_value (motive := fun S => B.IsSearch S → motive S) length S (fun _ => empty)
    (fun α S new longest ih search => ?_) search
  have smaller : B.IsSearch S := ⟨fun β mem => search.starts β (mem_insert_of_mem mem), fun β s mem =>
    (mem_insert.1 (search.parent β s (mem_insert_of_mem mem))).resolve_left fun eq =>
      Nat.not_succ_le_self β.length (by simpa only [← eq, length] using longest _ mem)⟩
  exact next S α smaller search new (ih smaller)

theorem parent_of_insert {s : Step a} (search : B.IsSearch (insert (α.step s) S)) : α ∈ S :=
  (mem_insert.1 (search.parent α s (mem_insert_self _ _))).resolve_left fun eq =>
    Nat.succ_ne_self α.length (congrArg length eq).symm

/-- The course of a search depends only on the ports that it reveals. -/
theorem departure_eq (search : B.IsSearch S) (agree : Agree (known W S) W W') (mem : α ∈ S) :
    α.departure W' = α.departure W := by
  induction α with
  | root x => rfl
  | step α s ih =>
    have mem := search.parent α s mem
    rw [departure, departure, ih mem, agree (mem_known.2 ⟨α, mem, .inl rfl⟩)]

theorem sameOn (search : B.IsSearch S) (agree : Agree (known W S) W W') : SameOn S W W' := fun α mem => by
  rw [arrival, arrival, search.departure_eq agree mem, agree (mem_known.2 ⟨α, mem, .inl rfl⟩)]

theorem known_eq (search : B.IsSearch S) (agree : Agree (known W S) W W') : known W' S = known W S :=
  biUnion_congr rfl fun α mem => by rw [search.departure_eq agree mem, search.sameOn agree mem]

theorem next_departure_eq (search : B.IsSearch (insert α S)) (same : SameOn S W W') :
    α.departure W' = α.departure W := by
  cases α with
  | root x => rfl
  | step α s => exact same.departure_eq search.parent_of_insert s

/-- To bound the probability of an event, follow the search, and bound it for each good outcome. -/
theorem pr_le (search : B.IsSearch S) {E : Wiring a h → Prop} (good : Wiring a h → Prop) {c : ℝ} (nonneg : 0 ≤ c)
    (bound : ∀ W₁, Agree K W₀ W₁ → good W₁ → (given (K ∪ known W₁ S) W₁).pr E ≤ c) :
    (given K W₀).pr E ≤ c + (given K W₀).pr fun W => ¬good W := by
  rw [pr_reveal (known · S) fun _ _ => search.known_eq]
  refine (Law.ex_le_add_pr _ (bad := fun W₁ => ¬(Agree K W₀ W₁ ∧ good W₁)) nonneg (fun _ => Law.pr_le_one _ _)
    fun W₁ both => bound W₁ (not_not.1 both).1 (not_not.1 both).2).trans (add_le_add le_rfl ?_)
  exact Law.pr_mono_support _ fun W mem fails holds => fails ⟨mem_support_given.1 mem, holds⟩

/-- The ports of an isolated column that the search does not follow are still free. -/
theorem departure_free (search : B.IsSearch S) (isolated : B.Isolated S W α) {s : Step a} (new : α.step s ∉ S) :
    (α.step s).departure W ∉ B.ports ∪ known W S := by
  rw [mem_union, mem_known, departure_step]
  rintro (initial | ⟨β, mem, same | same⟩)
  · exact isolated.1 (B.column_mem (α.column W, leave (α.arrival W).2 s) initial)
  · cases β with
    | root x =>
      obtain rfl : (α.column W, leave (α.arrival W).2 s) = x := same
      exact isolated.1 (search.starts _ mem).1
    | step β s' =>
      obtain rfl := isolated.2 β (search.parent β s' mem) (congrArg Prod.fst same).symm
      obtain rfl : s = s' := leave_inj.1 (congrArg Prod.snd same)
      exact new mem
  · obtain rfl := isolated.2 β mem (congrArg Prod.fst same).symm
    exact leave_ne _ _ (congrArg Prod.snd same)

/-- Every revealed port belongs to an initial column or to one that the search has reached. -/
theorem column_mem (search : B.IsSearch S) {x : Socket a h} (revealed : x ∈ B.ports ∪ known W S) :
    x.1 ∈ B.columns ∪ S.image (column W) := by
  rw [mem_union, mem_known] at revealed
  obtain initial | ⟨α, mem, rfl | rfl⟩ := revealed
  · exact mem_union_left _ (B.column_mem x initial)
  · cases α with
    | root x => exact mem_union_left _ (search.starts _ mem).1
    | step α s => exact mem_union_right _ (mem_image_of_mem (column W) (search.parent α s mem))
  · exact mem_union_right _ (mem_image_of_mem (column W) mem)

end IsSearch

/-- An address and its beginnings form a search. -/
theorem Starts.exists_search (starts : B.Starts α) : ∃ S, B.IsSearch S ∧ α ∈ S ∧ #S ≤ α.length + 1 := by
  induction α with
  | root x => exact ⟨{root x}, ⟨by simpa using starts, by simp⟩, by simp, by simp⟩
  | step α s ih =>
    obtain ⟨S, search, mem, small⟩ := ih starts
    refine ⟨insert (α.step s) S, ⟨fun β mem => ?_, fun β s' mem' => mem_insert_of_mem ?_⟩, mem_insert_self _ _,
      (card_insert_le _ _).trans (Nat.succ_le_succ small)⟩
    · exact (mem_insert.1 mem).elim (· ▸ starts) (search.starts β)
    · exact (mem_insert.1 mem').elim (fun eq => (step.inj eq).1 ▸ mem) (search.parent β s')

end Seed
end RandomWiring.Exploration
