import TestableCodes.Light.Copy

/-!
# There is no twist (Lemma 6.5, Step 4)

We number one list, and copy the numbering to all other coordinates by steps on the left. Step 3 says that this is
consistent. A step on the right then permutes the numbers. The permutation depends neither on the starting point of the
step nor on its length, and so it is the identity. This is the argument of Section 2.4.
-/

noncomputable section

namespace TestableCodes.Matchings

variable {F S : Type} [Field F] [Fintype F] [Group S] {ν : ℕ} {O : Set (G F ν)}

/-- We number the lists afresh: the member at `g` with the new number `j` is the one with the old number `number g j`.
The new numbering is **consistent** if every step, on either side, and every symmetry keeps it. -/
structure IsConsistent (M : Matchings O S) (number : G F ν → S) : Prop where
  left : ∀ {g i x}, g ∈ O → u i x * g ∈ O → M.π g (u i x * g) * number g = number (u i x * g)
  right : ∀ {g i x}, g ∈ O → g * u i x ∈ O → M.π g (g * u i x) * number g = number (g * u i x)
  smul : ∀ τ {g}, g ∈ O → M.sym τ g * number g = number (τ • g)

variable [Alphabet F] [Finite S] [NeZero ν]

/-! ## Copying a numbering by steps on the left -/

/-- A numbering of every list that a copy of `G` among the lifts preserves. -/
structure Numbering (M : Matchings O S) where
  number : G F ν → S
  copy : G F ν →* M.Lift
  copy_u : ∀ i x, copy (u i x) = M.step i x
  sends : ∀ {g h}, g ∈ O → h * g ∈ O → (copy h).Sends g (h * g) (number (h * g) * (number g)⁻¹)

variable {M : Matchings O S} {g g' : G F ν} {i : ZMod 3} {x : F}

/-- We keep the numbers at one coordinate `g₀`, and carry them to `g` by the copy of `g g₀⁻¹`. -/
theorem nonempty_numbering {copy : G F ν →* M.Lift} (copy_u : ∀ i x, copy (u i x) = M.step i x) :
    Nonempty M.Numbering := by
  have base (h : G F ν) : Lift.proj M (copy h) = h := by
    induction h using G.induction with
    | one => rw [map_one, map_one]
    | step h i x ih => rw [map_mul, map_mul, ih, copy_u, proj_step]
  obtain ⟨g₀, h₀⟩ := M.nonempty
  let number (g : G F ν) := (copy (g * g₀⁻¹)).map g₀
  have carry {g} (hg : g ∈ O) : (copy (g * g₀⁻¹)).Sends g₀ g (number g) :=
    ⟨h₀, hg, eq_mul_inv_iff_mul_eq.1 (base _), rfl⟩
  refine ⟨number, copy, copy_u, fun {g h} source target => ?_⟩
  have detour : copy h = copy (h * g * g₀⁻¹) * (copy (g * g₀⁻¹))⁻¹ := by simp [mul_assoc]
  rw [detour]
  exact (carry target).mul (carry source).inv

namespace Numbering
variable (N : M.Numbering)

/-- A step on the left keeps the numbering. -/
theorem keeps_left (source : g ∈ O) (target : u i x * g ∈ O) :
    M.π g (u i x * g) * N.number g = N.number (u i x * g) := by
  rw [← (M.step_sends source target).map_eq, ← N.copy_u, (N.sends source target).map_eq, inv_mul_cancel_right]

/-! ## The symmetries keep the numbering -/

theorem smul_copy (τ : Torus F) (h : G F ν) : τ • N.copy h = N.copy (τ • h) := by
  induction h using G.induction with
  | one => simp
  | step h i x ih => simp only [map_mul, smul_mul', ih, smul_u, N.copy_u, smul_step]

/-- The permutation of the numbers that a symmetry makes at `g`. -/
def renumbering (τ : Torus F) (g : G F ν) : S := (N.number (τ • g))⁻¹ * (M.sym τ g * N.number g)

/-- A symmetry takes steps on the left to steps on the left, so at worst it renumbers all the lists alike. -/
theorem renumbering_eq (τ : Torus F) (hg : g ∈ O) (hg' : g' ∈ O) : N.renumbering τ g' = N.renumbering τ g := by
  obtain ⟨h, rfl⟩ : ∃ h, h * g = g' := ⟨g' * g⁻¹, inv_mul_cancel_right g' g⟩
  have moved := (N.sends hg hg').smul τ
  rw [smul_copy, smul_mul'] at moved
  -- We now have two descriptions of what the copy of `τ • h` does at `τ • g`.
  have same := (N.sends moved.source moved.target).map_eq.symm.trans moved.map_eq
  simp only [renumbering, smul_mul', mul_inv_eq_iff_eq_mul.1 same]
  group

/-- It does not even do that, because the torus cannot act on a short list. -/
theorem keeps_smul (prime : (bits F).Prime) (small : Nat.card S ≤ bits F) (τ : Torus F) (hg : g ∈ O) :
    M.sym τ g * N.number g = N.number (τ • g) := by
  let action : Torus F →* S := .mk' (N.renumbering · g) fun τ τ' => by
    rw [← N.renumbering_eq τ hg (M.smul_mem τ' hg)]
    simp only [renumbering, M.sym_mul τ τ' hg, mul_smul]
    group
  exact (inv_mul_eq_one.1 (Torus.map_eq_one prime small action τ)).symm

/-! ## The steps on the right keep the numbering -/

/-- The permutation of the numbers that the matching from `a` to `b` makes. -/
def twist (a b : G F ν) : S := (N.number b)⁻¹ * (M.π a b * N.number a)

/-- The opposite sides of a square make the same permutation. -/
theorem twist_mul_left {h : G F ν} (adjacent : Adjacent g g') (hg : g ∈ O) (hg' : g' ∈ O) (moved : h * g ∈ O)
    (moved' : h * g' ∈ O) : N.twist (h * g) (h * g') = N.twist g g' := by
  have square := (N.sends hg moved).eq_of_adjacent (N.sends hg' moved') adjacent
  simp only [twist, mul_inv_eq_iff_eq_mul.1 square]
  group

/-- The permutation `ω (x)` that a step of length `x` on the right makes, from some starting point. -/
def ω (i : ZMod 3) (x : F) : S :=
  let g := (M.exists_mul_right_mem (u i x) 1).choose
  N.twist g (g * u i x)

/-- **The starting point does not matter.** -/
theorem ω_eq (hg : g ∈ O) (hx : g * u i x ∈ O) : N.ω i x = N.twist g (g * u i x) := by
  have any (a : G F ν) (ha : a ∈ O) (hax : a * u i x ∈ O) : N.twist a (a * u i x) = N.twist g (g * u i x) := by
    obtain ⟨h, rfl⟩ : ∃ h, h * g = a := ⟨a * g⁻¹, inv_mul_cancel_right a g⟩
    rw [mul_assoc] at hax ⊢
    exact N.twist_mul_left (adjacent_step ..) hg hx ha hax
  obtain ⟨ha, hax, -⟩ := (M.exists_mul_right_mem (u i x) 1).choose_spec
  exact any _ ha hax

/-- Two steps add up to a third. -/
theorem ω_add (i : ZMod 3) (x y : F) : N.ω i (x + y) = N.ω i y * N.ω i x := by
  obtain ⟨g, source, middle, target⟩ := M.exists_mul_right_mem (u i x) (u i (x + y))
  rw [N.ω_eq source target, twist,
    ← M.trans ⟨source, mem_window_self ..⟩ ⟨middle, mul_step_mem_window i i g x⟩ ⟨target, mul_step_mem_window ..⟩]
  rw [u_add, ← mul_assoc g] at target ⊢
  simp only [N.ω_eq source middle, N.ω_eq middle target, twist]
  group

variable (prime : (bits F).Prime) (small : Nat.card S ≤ bits F)
include prime small

/-- **The length does not matter**, because a symmetry changes the length and keeps the numbering. -/
theorem ω_smul (i : ZMod 3) (τ : Torus F) (x : F) : N.ω i (root (i - 1) i τ * x) = N.ω i x := by
  obtain ⟨g, hg, hx, -⟩ := M.exists_mul_right_mem (u i x) 1
  have scaled : τ • g * u i (root (i - 1) i τ * x) = τ • (g * u i x) := by rw [smul_mul', smul_u]
  rw [N.ω_eq hg hx, N.ω_eq (M.smul_mem τ hg) (by rw [scaled]; exact M.smul_mem τ hx), scaled]
  simp only [twist, M.π_smul_of_adjacent τ hg hx (adjacent_step ..), ← N.keeps_smul prime small τ hg,
    ← N.keeps_smul prime small τ hx]
  group

/-- So `ω² = ω`, and a step on the right keeps the numbering too. -/
theorem keeps_right (hg : g ∈ O) (hx : g * u i x ∈ O) : M.π g (g * u i x) * N.number g = N.number (g * u i x) := by
  obtain ⟨y, same⟩ := exists_add_eq_of_scaling (N.ω i) (N.ω_smul prime small i) x
  have identity : N.ω i x = 1 := by simpa [N.ω_add] using same
  rw [N.ω_eq hg hx] at identity
  exact (inv_mul_eq_one.1 identity).symm

end Numbering

/-- **Lemma 6.5, for numbered lists.** If the lists are too short for the torus to act on their permutations, then they
have a consistent numbering. -/
theorem exists_consistent_numbering (M : Matchings O S) (prime : (bits F).Prime) (small : Nat.card S ≤ bits F) :
    ∃ number, M.IsConsistent number := by
  obtain ⟨copy, copy_u⟩ := M.exists_copy prime small
  obtain ⟨N⟩ := nonempty_numbering copy_u
  exact ⟨N.number, N.keeps_left, N.keeps_right prime small, fun τ _ => N.keeps_smul prime small τ⟩

end TestableCodes.Matchings
