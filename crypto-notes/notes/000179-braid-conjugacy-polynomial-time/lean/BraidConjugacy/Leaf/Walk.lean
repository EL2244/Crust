import BraidConjugacy.Leaf.Steady

/-!
# Walking around the circle

Stepping from each basin to the next, we get all the way around the boundary in a number of steps that depends only on
the number of pegs, unless we meet a fixed loop. Indeed, among many basins some return is wide enough to be the same for
all iterates, and then it is fixed. This takes the place of the bound on the number of basins in the paper's
Section 12.
-/

noncomputable section

namespace BraidConjugacy

variable {n H L : ℕ} {a b x y : F} {w : ℕ → F} {g γ φ : Braid}

/-- `g` moves `a` up, and its first iterates reveal the loop `b` in the next basin. -/
structure StepsUp (n : ℕ) (g : Braid) (a b : F) : Prop where
  up : a < g • a
  near : b ∈ nearby (g ^ (iterations n : ℤ) • a) a
  adjacent : Adjacent g a b

/-- A step over an attracting leaf or over a repelling one. -/
def Steps (n : ℕ) (g : Braid) (a b : F) : Prop := StepsUp n g a b ∨ StepsUp n g⁻¹ a b

/-- `γ` fixes all the iterates of `a`. -/
def FixesIterates (γ g : Braid) (a : F) : Prop := ∀ k : ℤ, γ • g ^ k • a = g ^ k • a

theorem FixesIterates.inv (h : FixesIterates γ g a) : FixesIterates γ g⁻¹ a := fun k => by simpa using h (-k)

theorem FixesIterates.zpow_smul (h : FixesIterates γ g a) (t : ℤ) : FixesIterates γ g (g ^ t • a) := fun k => by
  rw [zpow_smul_zpow, h]

theorem FixesIterates.of_crossing (ha : FixesIterates γ g a) (hb : FixesIterates γ g b) (h : x ∈ crossings a b) :
    FixesIterates γ g x := fun k => fixed_of_mem_crossings (ha k) (hb k) ((act_mem_crossings _).2 h)

theorem Steps.essential (h : Steps n g a b) (hg : g ∈ Br 0 n) (ha : Essential n a) : Essential n b := by
  have key {g : Braid} (hg : g ∈ Br 0 n) (h : StepsUp n g a b) :=
    (isLoop_of_nearby (ha.smul (zpow_mem hg _)).toIsLoop ha.toIsLoop h.near).essential_of_moved hg h.adjacent.smul_lt.ne
  exact h.elim (key hg) (key (inv_mem hg))

theorem Steps.lt (h : Steps n g a b) (hx : x ∈ basin g a) (hy : y ∈ basin g b) : x < y := by
  rcases h with h | h
  · exact (h.adjacent.of_mem_basin hx hy).above.lt mem_basin_self
  · rw [← basin_inv] at hx hy
    exact (h.adjacent.of_mem_basin hx hy).above.lt mem_basin_self

theorem Steps.covers (h : Steps n g a b) (ha : a ≤ x) (hb : x ≤ b) : x ∈ basin g a ∨ x ∈ basin g b := by
  have key {g : Braid} (h : StepsUp n g a b) : x ∈ basin g a ∨ x ∈ basin g b :=
    (mem_basin_or_above mem_basin_self ha).imp_right (h.adjacent.mem_basin · hb)
  exact h.elim key fun h => by simpa only [basin_inv] using key h

/-- A step is made of crossings of iterates, so a braid that fixes the iterates of one loop fixes those of the next. -/
theorem Steps.fixesIterates (h : Steps n g a b) (ha : FixesIterates γ g a) : FixesIterates γ g b := by
  have key {g : Braid} (ha : FixesIterates γ g a) (h : StepsUp n g a b) : FixesIterates γ g b :=
    h.near.elim (fun hb => (ha.zpow_smul _).of_crossing ha hb.1)
      fun ⟨_, hu, hb⟩ => (ha.zpow_smul _).of_crossing ((ha.zpow_smul _).of_crossing ha hu.1) hb.1
  exact h.elim (key ha) fun h => by simpa using (key ha.inv h).inv

/-- What one step can add to the size of a loop, for a braid of `L` letters. -/
def stepGrowth (n L : ℕ) : ℕ := 3 * (iterations n * L) + 2 * (n + 1)

theorem small_of_nearby_iterate (hg : g ∈ Br 0 n) (short : Short L g) (la : IsLoop n a) (ha : Small H a)
    (hb : b ∈ nearby (g ^ (iterations n : ℤ) • a) a) : Small (H + stepGrowth n L) b := by
  rw [stepGrowth, ← add_assoc]
  exact small_of_nearby (la.smul (zpow_mem hg _)) la ((short.zpow (iterations n)).small ha) (ha.mono (by omega)) hb

/-- `w 0, w 1, …` lie in consecutive basins. -/
structure IsWalk (n : ℕ) (g : Braid) (w : ℕ → F) : Prop where
  mem : g ∈ Br 0 n
  start : Essential n (w 0)
  steps : ∀ k < iterations n, Steps n g (w k) (w (k + 1))

theorem IsWalk.induction {P : ℕ → Prop} (h : IsWalk n g w) (zero : P 0)
    (succ : ∀ k < iterations n, Steps n g (w k) (w (k + 1)) → P k → P (k + 1)) : ∀ k ≤ iterations n, P k
  | 0, _ => zero
  | k + 1, hk => succ k hk (h.steps k hk) (h.induction zero succ k (Nat.le_of_succ_le hk))

theorem IsWalk.essential (h : IsWalk n g w) : ∀ k ≤ iterations n, Essential n (w k) :=
  h.induction h.start fun _ _ step => step.essential h.mem

/-- The sizes of the loops of a walk grow only linearly. -/
theorem IsWalk.small (h : IsWalk n g w) (short : Short L g) (start : Small H (w 0)) :
    ∀ k ≤ iterations n, Small (H + k * stepGrowth n L) (w k) :=
  h.induction (by simpa) fun k hk step ih => by
    rw [Nat.succ_mul, ← add_assoc]
    have := (h.essential k hk.le).toIsLoop
    exact step.elim (small_of_nearby_iterate h.mem short this ih ·.near)
      (small_of_nearby_iterate (inv_mem h.mem) short.inv this ih ·.near)

/-- A walk skips no basin. -/
theorem IsWalk.covers (h : IsWalk n g w) (hx : w 0 ≤ x) : ∀ k ≤ iterations n, x ≤ w k → ∃ i ≤ k, x ∈ basin g (w i) :=
  h.induction (fun le => ⟨0, le_rfl, le_antisymm hx le ▸ mem_basin_self⟩) fun k _ step ih le => by
    rcases le_total x (w k) with le' | le'
    · exact (ih le').imp fun _ h => ⟨by omega, h.2⟩
    · exact (step.covers le' le).elim (⟨k, by omega, ·⟩) (⟨k + 1, le_rfl, ·⟩)

/-- **A walk visits every basin within one turn,** unless two of its loops have a fixed return. -/
theorem IsWalk.goes_around (h : IsWalk n g w) :
    (∃ i ≤ iterations n, ∃ j ≤ iterations n, ∃ u ∈ returns (w i) (w j), Essential n u ∧ g • u = u) ∨
      ∀ x, w 0 ≤ x → x ≤ turn n • w 0 → ∃ i ≤ iterations n, x ∈ basin g (w i) := by
  have long : 2 * wedgesFor (disc n).bound ≤ iterations n := by rw [iterations_eq, iterationsFor]; omega
  rcases le_total (turn n • w 0) (w (2 * wedgesFor (disc n).bound)) with far | close
  · exact .inr fun x x₀ x₁ => (h.covers x₀ _ long (x₁.trans far)).imp fun _ h => ⟨by omega, h.2⟩
  -- The even loops bound wedges that contain the basins of the odd ones. All the iterates of a wide return are then
  -- crossings of the same two odd loops.
  have between (t : ℤ) (i : ℕ) (hi : i < wedgesFor (disc n).bound) :
      w (2 * i) ≤ g ^ t • w (2 * i + 1) ∧ g ^ t • w (2 * i + 1) < w (2 * (i + 1)) :=
    ⟨((h.steps (2 * i) (by omega)).lt mem_basin_self (zpow_smul_mem_basin t)).le,
      (h.steps (2 * i + 1) (by omega)).lt (zpow_smul_mem_basin t) mem_basin_self⟩
  obtain ⟨i, hi, j, hj, u, eu, wide, -, hu⟩ := exists_common_return (fun i => w (2 * i)) (fun i => w (2 * i + 1))
    (fun i hi => h.essential _ (by omega)) (by simpa using between 0) close
  refine .inl ⟨2 * i + 1, by omega, 2 * j + 1, by omega, u, hu, eu,
    fixed_of_finite (finite_crossings_loops (w (2 * i + 1)) (w (2 * j + 1))) fun t => ?_⟩
  simpa only [zpow_neg, smul_inv_smul] using (act_mem_crossings (g ^ (t : ℤ))).2
    (wide _ _ (between (-t) i hi).1 (between (-t) i hi).2.le (between (-t) j hj).1 (between (-t) j hj).2.le)

/-- Every essential loop can be turned into the interval from `a` to its next turn. -/
theorem exists_turns_between (ha : Essential n a) (hx : Essential n x) :
    ∃ j : ℤ, a ≤ turn n ^ j • x ∧ turn n ^ j • x ≤ turn n • a := by
  obtain ⟨j, j₀, j₁⟩ := exists_floor ha.lt_turn (hx.mem_basin_turn ha)
  rw [← zpow_smul_smul] at j₁
  exact ⟨-j, by simpa only [zpow_neg, inv_smul_smul] using (act_le_act (turn n ^ (-j))).2 j₀,
    by simpa only [zpow_neg, inv_smul_smul] using (act_le_act (turn n ^ (-j))).2 j₁.le⟩

/-! ## Braids that fix no loop -/

/-- `g` is steady and fixes no essential loop. In the paper's terms, it is pseudo-Anosov outside its tubes and fixes the
ends of the basins at the outer puncture. -/
structure Stretches (n : ℕ) (g : Braid) : Prop extends Steady n g where
  moved {x : F} : Essential n x → g • x ≠ x

theorem Stretches.inv (hg : Stretches n g) : Stretches n g⁻¹ :=
  ⟨hg.toSteady.inv, fun hx e => hg.moved hx (inv_smul_eq_iff.1 e).symm⟩

theorem Stretches.conj (hg : Stretches n g) (hφ : φ ∈ Br 0 n) : Stretches n (φ * g * φ⁻¹) :=
  ⟨hg.toSteady.conj hφ, fun hx e => hg.moved (hx.smul (inv_mem hφ))
    (eq_inv_smul_iff.2 (by rwa [mul_smul, mul_smul] at e))⟩

/-- From any essential loop there is a step, unless the loop or one of its returns is fixed. -/
theorem exists_steps (hg : g ∈ Br 0 n) (ha : Essential n a) :
    g • a = a ∨ RevealsFixed g (iterations n) a ∨ ∃ b, Steps n g a b := by
  rcases lt_trichotomy (g • a) a with down | fixed | up
  · refine .inr (((disc n).exists_adjacent (disc_invariant (inv_mem hg)) ha.toIsLoop (lt_inv_smul down)
      (iterations_eq n).ge).imp (fun ⟨k, hk, u, hu, fixed⟩ => ?_)
      fun ⟨b, hb, next⟩ => ⟨b, .inr ⟨lt_inv_smul down, hb, next⟩⟩)
    exact revealsFixed_of_mem (i := -k) (j := 0) (by simpa using hu) (inv_smul_eq_iff.1 fixed).symm
      (by omega) (by omega)
  · exact .inl fixed
  · exact .inr (((disc n).exists_adjacent (disc_invariant hg) ha.toIsLoop up (iterations_eq n).ge).imp_right
      fun ⟨b, hb, next⟩ => ⟨b, .inl ⟨up, hb, next⟩⟩)

theorem Stretches.not_revealsFixed {m : ℕ} (hg : Stretches n g) (ha : Essential n a) : ¬ RevealsFixed g m a :=
  fun ⟨_, _, _, hu, fixed⟩ => hg.moved (hg.essential_of_return ha hu) fixed

/-- If the braid stretches, then from every essential loop there is a walk that goes all the way around. -/
theorem Stretches.exists_walk (hg : Stretches n g) (ha : Essential n a) :
    ∃ w, IsWalk n g w ∧ w 0 = a ∧ ∀ x, a ≤ x → x ≤ turn n • a → ∃ i ≤ iterations n, x ∈ basin g (w i) := by
  have step (x : {x // Essential n x}) : ∃ y : {x // Essential n x}, Steps n g x y :=
    let ⟨y, h⟩ := ((exists_steps hg.mem x.2).resolve_left (hg.moved x.2)).resolve_left (hg.not_revealsFixed x.2)
    ⟨⟨y, h.essential hg.mem x.2⟩, h⟩
  choose next step using step
  have walk : IsWalk n g fun k => (next^[k] ⟨a, ha⟩).1 :=
    ⟨hg.mem, ha, fun k _ => by simpa only [Function.iterate_succ_apply'] using step _⟩
  exact ⟨_, walk, rfl, walk.goes_around.resolve_left fun ⟨_, _, _, _, _, _, eu, fixed⟩ => hg.moved eu fixed⟩

end BraidConjugacy
