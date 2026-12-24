import SubgroupMembership.Background.ArtinGroups

/-!
# Ping-pong for a graph without triangles

A criterion for a right-angled Artin group to act faithfully. Each generator leaves a mark on the points that it moves.
A neighbouring generator may weaken the mark, but only one neighbour at a time has to be survived, because no three
generators commute.
-/

namespace SubgroupMembership.ArtinGroup

open PresentedGroup (of)

variable {V G Ω : Type} [Group G] [MulAction G Ω] {Γ : SimpleGraph V} {g : ArtinGroup Γ}

/-! ## Syllables -/

/-- The element is a product of this many powers of generators. -/
inductive HasSyllables : ArtinGroup Γ → ℕ → Prop
  | one : HasSyllables 1 0
  | cons {g m} (v : V) (n : ℤ) : HasSyllables g m → HasSyllables (of v ^ n * g) (m + 1)

theorem exists_hasSyllables (g : ArtinGroup Γ) : ∃ m, HasSyllables g m := by
  obtain ⟨w, rfl⟩ := FreeGroup.mem_closure_range_iff.1 (show g ∈ Subgroup.closure (Set.range of) by simp)
  refine ⟨w.length, ?_⟩
  induction w with
  | nil => exact .one
  | cons l w ih =>
    obtain ⟨v, _ | _⟩ := l
    · simpa using ih.cons v (-1)
    · simpa using ih.cons v 1

open Classical in
/-- The least number of powers of generators of which the element is a product. -/
noncomputable def syllables (g : ArtinGroup Γ) : ℕ := Nat.find (exists_hasSyllables g)

open Classical in
theorem syllables_mul_le (v : V) (n : ℤ) (g : ArtinGroup Γ) : syllables (of v ^ n * g) ≤ syllables g + 1 :=
  Nat.find_min' _ ((Nat.find_spec (exists_hasSyllables g)).cons v n)

/-- Some shortest spelling of `g` begins with a power of `v`. -/
def BeginsWith (g : ArtinGroup Γ) (v : V) : Prop :=
  ∃ (n : ℤ) (h : ArtinGroup Γ), n ≠ 0 ∧ g = of v ^ n * h ∧ syllables h < syllables g

open Classical in
theorem exists_beginsWith (ne : g ≠ 1) : ∃ v, BeginsWith g v := by
  obtain ⟨m, hm, spelling⟩ : ∃ m, syllables g = m ∧ HasSyllables g m :=
    ⟨_, rfl, Nat.find_spec (exists_hasSyllables g)⟩
  cases spelling with
  | one => exact absurd rfl ne
  | @cons h m v n rest =>
    have le : syllables h ≤ m := Nat.find_min' _ rest
    refine ⟨v, n, h, ?_, rfl, by omega⟩
    rintro rfl
    rw [zpow_zero, one_mul] at hm
    omega

/-! ## The criterion -/

/-- The points in `strong v` and `weak v` bear the mark of the generator `v`, and the point `x` bears no mark. -/
structure IsPingPong (f : ArtinGroup Γ →* G) (x : Ω) (strong weak : V → Set Ω) : Prop where
  unmarked : ∀ v, x ∉ weak v
  weaken : ∀ v, strong v ⊆ weak v
  start : ∀ v, ∀ n : ℤ, n ≠ 0 → f (of v) ^ n • x ∈ strong v
  crossing : ∀ u v, u ≠ v → ¬Γ.Adj u v → ∀ n : ℤ, n ≠ 0 → ∀ y ∈ weak v, f (of u) ^ n • y ∈ strong u
  commuting : ∀ u v, Γ.Adj u v → ∀ n : ℤ, ∀ y ∈ strong v, f (of u) ^ n • y ∈ weak v

namespace IsPingPong

variable {f : ArtinGroup Γ →* G} {x : Ω} {strong weak : V → Set Ω} (game : IsPingPong f x strong weak)
  (noTriangle : Γ.CliqueFree 3)
include game noTriangle

/-- Every element other than 1 leaves the mark of one of the generators with which it can begin. -/
theorem exists_mark (ne : g ≠ 1) : ∃ v, BeginsWith g v ∧ f g • x ∈ weak v := by
  induction hm : syllables g using Nat.strong_induction_on generalizing g with | _ m ih =>
  subst hm
  have smul (v : V) (n : ℤ) (h : ArtinGroup Γ) : f (of v ^ n * h) • x = f (of v) ^ n • f h • x := by
    rw [map_mul, map_zpow, mul_smul]
  -- after a shorter element, a generator leaves its mark unless it commutes with the one whose mark is there
  have marks (h : ArtinGroup Γ) (lt : syllables h < syllables g) :
      (∀ v, ∀ n : ℤ, n ≠ 0 → f (of v ^ n * h) • x ∈ strong v) ∨
        ∃ w, BeginsWith h w ∧ ∀ v, v ≠ w → ¬Γ.Adj v w → ∀ n : ℤ, n ≠ 0 → f (of v ^ n * h) • x ∈ strong v := by
    rcases eq_or_ne h 1 with rfl | ne
    · exact .inl (by simpa using game.start)
    · obtain ⟨w, begins, mark⟩ := ih _ lt ne rfl
      exact .inr ⟨w, begins, fun v ne far n hn => smul v n h ▸ game.crossing v w ne far n hn _ mark⟩
  obtain ⟨u, a, h, ha, eq, lt⟩ := exists_beginsWith ne
  have first (mark : f (of u ^ a * h) • x ∈ strong u) : ∃ v, BeginsWith g v ∧ f g • x ∈ weak v :=
    ⟨u, ⟨a, h, ha, eq, lt⟩, eq ▸ game.weaken u mark⟩
  obtain all | ⟨v, ⟨b, h', hb, rfl, lt'⟩, others⟩ := marks h lt
  · exact first (all u a ha)
  by_cases adj : Γ.Adj u v
  case neg =>
    refine first (others u ?_ adj a ha)
    rintro rfl
    have := syllables_mul_le u (a + b) h'
    rw [zpow_add, mul_assoc, ← eq] at this
    omega
  -- now `g` begins with two commuting syllables, which can be taken in either order
  have eq' : g = of v ^ b * (of u ^ a * h') := by rw [eq, ← mul_assoc, ((commute adj).zpow_zpow a b).eq, mul_assoc]
  have second {u v : V} {a b : ℤ} (adj : Γ.Adj u v) (hb : b ≠ 0) (eq : g = of u ^ a * (of v ^ b * h'))
      (mark : f (of v ^ b * h') • x ∈ strong v) : ∃ v, BeginsWith g v ∧ f g • x ∈ weak v := by
    refine ⟨v, ⟨b, of u ^ a * h', hb, ?_, by have := syllables_mul_le u a h'; omega⟩, ?_⟩
    · rw [eq, ← mul_assoc, ((commute adj).zpow_zpow a b).eq, mul_assoc]
    · rw [eq, smul]
      exact game.commuting u v adj a _ mark
  have different {u v w : V} {a b : ℤ} (eq : g = of u ^ a * (of v ^ b * h')) : BeginsWith h' w → v ≠ w := by
    rintro ⟨c, h'', -, rfl, lt''⟩ rfl
    have := (syllables_mul_le u a _).trans (Nat.succ_le_succ (syllables_mul_le v (b + c) h''))
    rw [zpow_add, mul_assoc, ← eq] at this
    omega
  obtain all | ⟨w, begins, others⟩ := marks h' (lt'.trans lt)
  · exact second adj hb eq (all v b hb)
  by_cases near : Γ.Adj u w
  · have far := Γ.isIndepSet_neighborSet_of_triangleFree noTriangle u adj near (different eq begins)
    exact second adj hb eq (others v (different eq begins) far b hb)
  · exact second adj.symm ha eq' (others u (different eq' begins) near a ha)

theorem injective : Function.Injective f := (injective_iff_map_eq_one f).2 fun g hg => by_contra fun ne => by
  obtain ⟨v, -, mark⟩ := game.exists_mark noTriangle ne
  exact game.unmarked v (by simpa [hg] using mark)

end IsPingPong

end SubgroupMembership.ArtinGroup
