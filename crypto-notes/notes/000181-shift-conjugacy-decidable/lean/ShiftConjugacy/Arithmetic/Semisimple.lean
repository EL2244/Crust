import ShiftConjugacy.Arithmetic.Paths
import ShiftConjugacy.Arithmetic.Neighbours
import ShiftConjugacy.Arithmetic.Shapes
/-!
# Small isomorphisms of lattices over a semisimple order

This takes the place of the algorithms of Grunewald and Segal. Given an isomorphism u, join a normed lattice to its
preimage by a path (`Paths`), and choose a reduced frame at each point (`Reduced`). Modulo a subgroup H of finite index,
consecutive frames differ by a small matrix (`Neighbours`). The frames fall into a bounded number of classes modulo H
(`Shapes`), so the path can be cut down to a bounded length. Thus u is small modulo H.

It is the argument by which the continued fraction of √d, being periodic, bounds the least solution of Pell's equation.
-/
namespace ShiftConjugacy.Arithmetic
open Matrix Filter Finset NormedLattice
open scoped Nat
variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I] {n c : ℕ} {G G' : NormedLattice ι} {f f' : Frame ι}
  {D : Set (ι → ℚ)} {H : Subgroup (Frame ι)}

/-- The size of one step between frames that are reduced with the bound `c`. -/
def stepBound (n c : ℕ) : ℕ := correctionBound (c * (2 * n) * c + c) (n ! * n ! * (c ! * c !))

/-- The size of a step, to the power of the number of classes of frames. -/
def semisimpleBound (n : ℕ) : ℕ :=
  stepBound n (reducedBound n + n * n * n) ^ (shapeBound (reducedBound n + n * n * n) * n)

namespace Action
variable (A : Action ι I)

/-- An endomorphism of the module D. -/
def IsEndo (D : Set (ι → ℚ)) (g : Matrix ι ι ℚ) : Prop := (∀ i, Commute (A.α i) g) ∧ ∀ v ∈ D, v ᵥ* g ∈ D

/-- What is used of a subgroup of index at most `n` in the automorphisms of D: two of any n + 1 automorphisms lie in the
same coset, and it contains the unipotent elements that are congruent to 1 modulo n!². -/
structure IsLarge (D : Set (ι → ℚ)) (H : Subgroup (Frame ι)) (n : ℕ) : Prop where
  pigeonhole : ∀ g : Fin (n + 1) → Frame ι, (∀ i, A.IsEndo D (g i).val ∧ A.IsEndo D (g i)⁻¹.val) →
    ∃ i j, i ≠ j ∧ g i * (g j)⁻¹ ∈ H
  unipotent : ∀ y, A.IsEndo D y → IsNilpotent y → ∃ h ∈ H, h.val = 1 + (n ! * n ! : ℚ) • y

variable {A}

/-- Modulo H, the reduced frames of adjacent lattices differ by a small matrix. -/
theorem IsLarge.step (large : A.IsLarge D H n) (hι : Fintype.card ι ≤ c) (adjacent : A.Adjacent n D G G')
    (h : Reduced c A.α G f) (h' : Reduced c A.α G' f') : ∃ γ ∈ H, Small (stepBound n c) (f * γ * f'⁻¹).val := by
  obtain ⟨s, near⟩ := h.near
  obtain ⟨s', near'⟩ := h'.near
  obtain ⟨y, ⟨t, nilpotent⟩, integral, commutes, small⟩ := exists_small_correction (m := n ! * n ! * (c ! * c !))
    (hι.trans (Nat.le_add_left ..)) (by have := n.factorial_pos; have := c.factorial_pos; positivity)
    (((near.trans adjacent.2.2).trans near'.symm).mono (Nat.le_add_right _ c))
  -- Out of the frame, and with its denominator cleared, y is a nilpotent endomorphism of D.
  have commute (i) : Commute (A.α i) ((c ! * c ! : ℚ) • (f⁻¹.val * y * f.val)) := by
    have := commutes _ ((h.small i).mono (Nat.le_add_left ..)) <| by
      simpa only [mul_one, _root_.mul_inv_rev, inv_inv, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left] using
        (h'.small i).mono (Nat.le_add_left c (c * (2 * n) * c))
    refine Commute.smul_right ?_ _
    simpa only [Commute, SemiconjBy, mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one] using
      congrArg (f⁻¹.val * · * f.val) this.eq
  have points (v) (hv : v ∈ G.points) : v ᵥ* ((c ! * c ! : ℚ) • (f⁻¹.val * y * f.val)) ∈ G.points := by
    simpa only [smul_vecMul, vecMul_smul, vecMul_vecMul, smul_smul] using
      near.forth.mem (((c ! : ℚ) • (v ᵥ* f⁻¹.val)) ᵥ* y)
        fun k => sum_mem fun j _ => mul_mem (near.back.mem v hv j) (integral j k)
  obtain ⟨γ, mem, e⟩ := large.unipotent _
    ⟨commute, adjacent.1.localize ▸ fun _ => mem_localize (A.generated _ commute) points⟩
    ⟨t, by rw [smul_pow, Units.conj_pow', nilpotent, mul_zero, zero_mul, smul_zero]⟩
  refine ⟨γ, mem, ?_⟩
  simpa only [Units.val_mul, e, mul_add, add_mul, mul_one, one_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    mul_assoc, Units.mul_inv_cancel_left, Nat.cast_mul, stepBound] using small

/-- The reduced frames fall into a bounded number of classes modulo H. -/
theorem IsLarge.few_frames (large : A.IsLarge D H n) (hι : Fintype.card ι ≤ c) (hI : Fintype.card I ≤ c)
    (f : Fin (shapeBound c * n + 1) → Frame ι) (h : ∀ k, ∃ G, A.Fits n D G ∧ Reduced c A.α G (f k)) :
    ∃ i j, i ≠ j ∧ (f i)⁻¹ * f j ∈ H := by
  choose G fits reduced using h
  obtain ⟨e, same⟩ := exists_equal_shapes hι hI fun k => shape c A.α (G k) (f k)
  have endo (i j) : A.IsEndo D ((f (e i))⁻¹ * f (e j)).val := by
    have commute := commute_of_shape_eq (reduced _) (reduced _) (same i j)
    have points := mem_of_shape_eq (reduced _) (reduced _) (same i j)
    exact ⟨commute, fun v hv =>
      (fits _).localize.le (mem_localize (A.generated _ commute) points ((fits _).localize.ge hv))⟩
  obtain ⟨i, j, ne, mem⟩ := large.pigeonhole (fun i => (f (e i))⁻¹ * f (e 0)) fun i => ⟨endo i 0, endo 0 i⟩
  exact ⟨e i, e j, e.injective.ne ne, by simpa [mul_assoc] using mem⟩

variable (A) in
/-- The reduced frames that, modulo H, are no larger than a product of `k` steps. -/
def within (D : Set (ι → ℚ)) (H : Subgroup (Frame ι)) (n c k : ℕ) : Set (Frame ι) :=
  {f | (∃ G, A.Fits n D G ∧ Reduced c A.α G f) ∧ ∃ γ ∈ H, Small (stepBound n c ^ k) (γ * f⁻¹).val}

theorem stepBound_pos : 0 < stepBound n c := Nat.add_pos_right _ (Nat.factorial_pos _)

theorem within_mono : Monotone (A.within D H n c) := fun _ _ le _ ⟨h, γ, mem, small⟩ =>
  ⟨h, γ, mem, small.mono (Nat.pow_le_pow_right stepBound_pos le)⟩

theorem IsLarge.within_succ (large : A.IsLarge D H n) (hι : Fintype.card ι ≤ c) (adjacent : A.Adjacent n D G G')
    (h : Reduced c A.α G f) (h' : Reduced c A.α G' f') {k : ℕ} :
    f ∈ A.within D H n c k → f' ∈ A.within D H n c (k + 1) := fun ⟨_, γ, mem, small⟩ => by
  obtain ⟨γ', mem', small'⟩ := large.step hι adjacent h h'
  refine ⟨⟨_, adjacent.2.1, h'⟩, _, mul_mem mem mem', ?_⟩
  simpa only [← Units.val_mul, mul_assoc, inv_mul_cancel_left, pow_succ] using small.mul small'

/-- These sets are unions of classes, so they soon stop growing. -/
theorem IsLarge.within_stable (large : A.IsLarge D H n) (hι : Fintype.card ι ≤ c) (hI : Fintype.card I ≤ c) :
    ∃ k ≤ shapeBound c * n, A.within D H n c (k + 1) ⊆ A.within D H n c k := by
  refine exists_stable within_mono fun f h => ?_
  have move {i j} (mem : (f i)⁻¹ * f j ∈ H) (k) : f i ∈ A.within D H n c k → f j ∈ A.within D H n c k :=
    fun ⟨_, γ, hγ, small⟩ => ⟨(h j).1, _, mul_mem hγ mem, by rwa [← mul_assoc, mul_inv_cancel_right]⟩
  obtain ⟨i, j, ne, mem⟩ := large.few_frames hι hI f fun k => (h k).1
  exact ⟨i, j, ne, fun k => ⟨move mem k, move (H.inv_mem mem) k⟩⟩

/-- **However long a path is, a reduced frame at its end is small modulo H.** Every lattice on the way has a reduced
frame, and these frames never leave the set at which the growth stopped. -/
theorem IsLarge.within_of_path (large : A.IsLarge D H n) (hι : Fintype.card ι ≤ n) (hI : Fintype.card I ≤ n)
    (hc : reducedBound n ≤ c) (near : Near n standard G 1) (fits : A.Fits n D G) (first : Reduced c A.α G 1)
    (path : Relation.ReflTransGen (A.Adjacent n D) G G') (last : Reduced c A.α G' f) :
    f ∈ A.within D H n c (shapeBound c * n) := by
  have le : n ≤ c := (Nat.le_add_left ..).trans hc
  obtain ⟨k, short, stable⟩ := large.within_stable (hι.trans le) (hI.trans le)
  suffices (∃ n, Near n standard G' 1) ∧ ∀ f, Reduced c A.α G' f → f ∈ A.within D H n c k from
    within_mono short (this.2 f last)
  clear last
  induction path with
  | refl =>
    have start : 1 ∈ A.within D H n c k :=
      ⟨⟨G, fits, first⟩, 1, one_mem _, by simpa using Bounded.one.mono (Nat.pow_pos stepBound_pos)⟩
    have stay := fits.adjacent fits (fun _ => Iff.rfl) fun v => by simp; linarith [apply_nonneg G.norm v]
    exact ⟨⟨_, near⟩, fun f h => stable (large.within_succ (hι.trans le) stay first h start)⟩
  | tail _ adjacent ih =>
    obtain ⟨⟨_, near⟩, ih⟩ := ih
    obtain ⟨f, h⟩ := exists_reduced hι hI A.casimir near (fun i => adjacent.1.bounded _ (A.α_mem i))
      fun i => adjacent.1.bounded _ (A.β_mem i)
    exact ⟨⟨_, mul_one (1 : Frame ι) ▸ near.trans adjacent.2.2⟩,
      fun f' h' => stable (large.within_succ (hι.trans le) adjacent (h.mono hc) h' (ih f (h.mono hc)))⟩

/-- **An isomorphism is small modulo a large subgroup.** Here `u` is an automorphism of the group G[1/a] that conjugates
the operators to other bounded operators. -/
theorem IsLarge.exists_small (large : A.IsLarge (G.localize A.a) H n) (hι : Fintype.card ι ≤ n)
    (hI : Fintype.card I ≤ n) (near : Near n standard G 1) (u : Frame ι) (commute : Commute A.a.val u.val)
    (bounded : ∀ x ∈ A.operators, Bounded n G G x ∧ Bounded n G G (u⁻¹.val * x * u.val))
    (integral : ∀ᶠ k in atTop, ∀ v ∈ G.points,
      v ᵥ* u.val ᵥ* A.a.val ^ k ∈ G.points ∧ v ᵥ* u⁻¹.val ᵥ* A.a.val ^ k ∈ G.points) :
    ∃ γ ∈ H, Small (semisimpleBound n) (γ * u).val := by
  have reduced {G' f} (near : Near n standard G' f) (fits : A.Fits n (G.localize A.a) G') :
      Reduced (reducedBound n + n * n * n) A.α G' f :=
    ⟨⟨_, near.mono (by unfold reducedBound; omega)⟩, fun i => (near.conj (fits.bounded _ (A.α_mem i))).mono (by omega)⟩
  -- The two ends of the path are G and its preimage under u, with the reduced frames 1 and u⁻¹.
  have fits : A.Fits n (G.localize A.a) G := ⟨fun x hx => (bounded x hx).1, rfl⟩
  obtain ⟨fits', path⟩ := path_to_preimage near commute bounded integral
  have near' := near.trans (Near.comap G u).symm
  rw [mul_one, one_mul] at near'
  exact (large.within_of_path hι hI (Nat.le_add_right ..) near fits (reduced near fits) path (reduced near' fits')).2

end Action
end ShiftConjugacy.Arithmetic
