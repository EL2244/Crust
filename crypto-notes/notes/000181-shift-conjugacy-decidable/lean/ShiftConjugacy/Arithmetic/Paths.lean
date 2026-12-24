import ShiftConjugacy.Arithmetic.Reduced
/-!
# Paths of lattices

Two normed lattices that become equal when `a` is inverted are joined by a path of short steps. As in Step 1 of
Lemma 14.2, the lattices on the way come from combining one lattice with a power of `a` times the other. The norms are
treated in the same way, with powers of 2. An operator that is bounded at both ends has the same bound all along the
path. Nothing is said about its length.
-/
namespace ShiftConjugacy.Arithmetic
open Matrix Filter Relation
open scoped Nat
variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I] {n : ℕ} {G G' G₁ G₂ : NormedLattice ι} {a : Frame ι}
  {g : Matrix ι ι ℚ} {D : Set (ι → ℚ)}

namespace NormedLattice

/-- The points of G[1/a]. -/
def localize (G : NormedLattice ι) (a : Frame ι) : Set (ι → ℚ) := {v | ∀ᶠ k in atTop, v ᵥ* a.val ^ k ∈ G.points}

/-- Intersect the lattices and add the norms. -/
def meet (G G' : NormedLattice ι) : NormedLattice ι := ⟨G.points ⊓ G'.points, G.norm + G'.norm⟩

/-- Divide the lattice by a^k and the norm by 2^k. -/
noncomputable def fade (G : NormedLattice ι) (a : Frame ι) (k : ℕ) : NormedLattice ι :=
  ⟨(G.comap (a.val ^ k)).points, (2 ^ k : NNReal)⁻¹ • G.norm⟩

omit [Fintype ι] [DecidableEq ι] in
theorem meet_norm (v : ι → ℚ) : (G.meet G').norm v = G.norm v + G'.norm v := rfl

theorem fade_norm (k : ℕ) (v : ι → ℚ) : (G.fade a k).norm v = G.norm v / 2 ^ k := inv_mul_eq_div ..

theorem mem_fade {v : ι → ℚ} {k : ℕ} : v ∈ (G.fade a k).points ↔ v ᵥ* a.val ^ k ∈ G.points := Iff.rfl

theorem localize_meet : (G.meet G').localize a = G.localize a ∩ G'.localize a := Set.ext fun _ => eventually_and

theorem localize_fade (k : ℕ) : (G.fade a k).localize a = G.localize a := by
  ext v
  simp only [localize, mem_fade, vecMul_vecMul, ← pow_add, Set.mem_ofPred_eq]
  conv_rhs => rw [← map_add_atTop_eq_nat k, eventually_map]

theorem vecMul_comm (h : Commute a.val g) (v : ι → ℚ) (k : ℕ) : v ᵥ* g ᵥ* a.val ^ k = v ᵥ* a.val ^ k ᵥ* g := by
  rw [vecMul_vecMul, vecMul_vecMul, h.pow_left k]

theorem mem_localize (commute : Commute a.val g) (h : ∀ v ∈ G.points, v ᵥ* g ∈ G'.points) {v : ι → ℚ}
    (hv : v ∈ G.localize a) : v ᵥ* g ∈ G'.localize a :=
  Eventually.mono hv fun k hk => by rw [vecMul_comm commute]; exact h _ hk

theorem localize_subset (h : ∃ k : ℕ, ∀ v ∈ G.points, v ᵥ* a.val ^ k ∈ G'.points) : G.localize a ⊆ G'.localize a :=
  h.elim fun k h _ hv => (localize_fade k).le (Eventually.mono hv fun _ => h _)

end NormedLattice

open NormedLattice

omit [DecidableEq ι] in
theorem Bounded.meet (h : Bounded n G G' g) (h' : Bounded n G₁ G₂ g) : Bounded n (G.meet G₁) (G'.meet G₂) g :=
  ⟨h.pos, fun v => (add_le_add (h.norm_le v) (h'.norm_le v)).trans (mul_add ..).ge,
    fun v hv => ⟨h.mem v hv.1, h'.mem v hv.2⟩⟩

theorem Bounded.fade (h : Bounded n G G g) (commute : Commute a.val g) (k : ℕ) :
    Bounded n (G.fade a k) (G.fade a k) g where
  pos := h.pos
  norm_le v := by rw [fade_norm, fade_norm, ← mul_div_assoc]; grw [h.norm_le v]
  mem v hv := by rw [mem_fade, smul_vecMul, vecMul_comm commute]; exact h.mem _ hv

/-- Fading a lattice once more is a short step. -/
theorem Near.fade_succ (h : Near n G G a) (k : ℕ) : Near (2 * n) (G.fade a k) (G.fade a (k + 1)) 1 := by
  have one_le : (1 : ℝ) ≤ n := Nat.one_le_cast.2 h.forth.pos
  replace h := h.mono (n' := 2 * n) (by omega)
  have half (v) : (G.fade a k).norm v = 2 * (G.fade a (k + 1)).norm v := by simp only [fade_norm]; ring
  refine ⟨⟨h.forth.pos, fun v => ?_, fun v hv => ?_⟩, h.forth.pos, fun v => ?_, fun v hv => ?_⟩ <;>
    simp only [inv_one, Units.val_one, vecMul_one, half, mem_fade, smul_vecMul, Nat.cast_mul, Nat.cast_ofNat]
  · nlinarith [apply_nonneg (G.fade a (k + 1)).norm v]
  · simpa only [vecMul_vecMul, pow_succ] using h.forth.mem _ (mem_fade.1 hv)
  · nlinarith [apply_nonneg (G.fade a (k + 1)).norm v]
  · simpa only [vecMul_vecMul, pow_succ, Units.mul_inv_cancel_right] using h.back.mem _ (mem_fade.1 hv)

/-! ## Lattices over a semisimple algebra -/

/-- Generators of a semisimple algebra of matrices, among them a Casimir element ∑ α_i ⊗ β_i and an invertible central
element `a`. -/
structure Action (ι I : Type) [Fintype ι] [DecidableEq ι] [Fintype I] where
  operators : Set (Matrix ι ι ℚ)
  (α β : I → Matrix ι ι ℚ)
  a : Frame ι
  α_mem : ∀ i, α i ∈ operators
  β_mem : ∀ i, β i ∈ operators
  a_mem : a.val ∈ operators
  inv_mem : a⁻¹.val ∈ operators
  casimir : IsCasimir α β
  central : ∀ x ∈ operators, Commute a.val x
  /-- All that is needed of the fact that `a` lies in the algebra of the α_i. -/
  generated : ∀ g, (∀ i, Commute (α i) g) → Commute a.val g

namespace Action
variable (A : Action ι I)

/-- The operators are bounded by `n` on `G`, and G[1/a] = D. -/
structure Fits (n : ℕ) (D : Set (ι → ℚ)) (G : NormedLattice ι) : Prop where
  bounded : ∀ x ∈ A.operators, Bounded n G G x
  localize : G.localize A.a = D

/-- A short step between two such lattices. -/
def Adjacent (n : ℕ) (D : Set (ι → ℚ)) (G G' : NormedLattice ι) : Prop :=
  A.Fits n D G ∧ A.Fits n D G' ∧ Near (2 * n) G G' 1

variable {A}

theorem Fits.meet_fade (h : A.Fits n D G) (h' : A.Fits n D G') (k : ℕ) : A.Fits n D (G.meet (G'.fade A.a k)) :=
  ⟨fun x hx => (h.bounded x hx).meet ((h'.bounded x hx).fade (A.central x hx) k),
    by rw [localize_meet, localize_fade, h.localize, h'.localize, Set.inter_self]⟩

/-- Changing the norm by a factor of at most 2 is a short step. -/
theorem Fits.adjacent (h : A.Fits n D G) (h' : A.Fits n D G') (points : ∀ v, v ∈ G.points ↔ v ∈ G'.points)
    (norms : ∀ v, G'.norm v ≤ 2 * G.norm v ∧ G.norm v ≤ 2 * G'.norm v) : A.Adjacent n D G G' := by
  refine ⟨h, h', Near.mono (n := 2) ?_ (Nat.le_mul_of_pos_right _ (h.bounded _ A.a_mem).pos)⟩
  refine ⟨⟨two_pos, fun v => ?_, fun v hv => ?_⟩, two_pos, fun v => ?_, fun v hv => ?_⟩ <;>
    simp only [inv_one, Units.val_one, vecMul_one]
  exacts [(norms v).1, G'.smul_mem (natCast_mem _ _) ((points v).1 hv),
    (norms v).2, G.smul_mem (natCast_mem _ _) ((points v).2 hv)]

/-- The second of two lattices fades away. -/
theorem Fits.path_from_meet (h : A.Fits n D G) (h' : A.Fits n D G')
    (points : ∀ᶠ k in atTop, ∀ v ∈ G.points, v ᵥ* A.a.val ^ k ∈ G'.points) {c : ℕ} (norms : Bounded c G G' 1) :
    ReflTransGen (A.Adjacent n D) (G.meet (G'.fade A.a 0)) G := by
  have near : Near n G' G' A.a := ⟨h'.bounded _ A.a_mem, h'.bounded _ A.inv_mem⟩
  have one : Bounded (2 * n) G G 1 := Bounded.one.mono (by have := near.forth.pos; omega)
  have path (k) : ReflTransGen (A.Adjacent n D) (G.meet (G'.fade A.a 0)) (G.meet (G'.fade A.a k)) := by
    induction k with
    | zero => exact .refl
    | succ k ih =>
      exact ih.tail ⟨h.meet_fade h' _, h.meet_fade h' _,
        one.meet (near.fade_succ k).forth, one.meet (near.fade_succ k).back⟩
  obtain ⟨k, points, large⟩ := (points.and (eventually_ge_atTop c)).exists
  refine (path k).tail ((h.meet_fade h' k).adjacent h (fun v => ⟨And.left, fun hv => ⟨hv, points v hv⟩⟩) fun v => ?_)
  have faint : (G'.fade A.a k).norm v ≤ G.norm v := (fade_norm k v).trans_le <| (div_le_iff₀' (by positivity)).2 <|
    (vecMul_one v ▸ norms.norm_le v : G'.norm v ≤ _).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast large.trans k.lt_two_pow_self.le) (apply_nonneg G.norm v))
  constructor <;> simp only [meet_norm] <;> linarith [apply_nonneg (G'.fade A.a k).norm v]

/-- **Two lattices that differ by bounded powers of `a` are joined by a path**, by way of their meet. -/
theorem Fits.path (h : A.Fits n D G) (h' : A.Fits n D G') {c : ℕ} (near : Near c G G' 1)
    (forth : ∀ᶠ k in atTop, ∀ v ∈ G.points, v ᵥ* A.a.val ^ k ∈ G'.points)
    (back : ∀ᶠ k in atTop, ∀ v ∈ G'.points, v ᵥ* A.a.val ^ k ∈ G.points) : ReflTransGen (A.Adjacent n D) G G' := by
  have : Std.Symm (A.Adjacent n D) := ⟨fun _ _ step => ⟨step.2.1, step.1, step.2.2.symm⟩⟩
  refine ((symm (h.path_from_meet h' forth near.forth)).tail ?_).trans (h'.path_from_meet h back near.back)
  refine (h.meet_fade h' 0).adjacent (h'.meet_fade h 0) (fun v => ?_) fun v => ?_
  · simp only [meet, AddSubgroup.mem_inf, mem_fade, pow_zero, vecMul_one, and_comm]
  · simp only [meet_norm, fade_norm, pow_zero, div_one]
    constructor <;> linarith [apply_nonneg G.norm v, apply_nonneg G'.norm v]

/-- **A lattice is joined by a path to its preimage** under an automorphism `u` of the group G[1/a], if `u` conjugates
the operators to other bounded operators. -/
theorem path_to_preimage {c : ℕ} (near : Near c standard G 1) {u : Frame ι} (commute : Commute A.a.val u.val)
    (bounded : ∀ x ∈ A.operators, Bounded n G G x ∧ Bounded n G G (u⁻¹.val * x * u.val))
    (integral : ∀ᶠ k in atTop, ∀ v ∈ G.points,
      v ᵥ* u.val ᵥ* A.a.val ^ k ∈ G.points ∧ v ᵥ* u⁻¹.val ᵥ* A.a.val ^ k ∈ G.points) :
    A.Fits n (G.localize A.a) (G.comap u.val) ∧ ReflTransGen (A.Adjacent n (G.localize A.a)) G (G.comap u.val) := by
  have forth : ∀ᶠ k in atTop, ∀ v ∈ G.points, v ᵥ* A.a.val ^ k ∈ (G.comap u.val).points :=
    integral.mono fun k h v hv => by rw [NormedLattice.mem_comap, ← vecMul_comm commute]; exact (h v hv).1
  have back : ∀ᶠ k in atTop, ∀ v ∈ (G.comap u.val).points, v ᵥ* A.a.val ^ k ∈ G.points :=
    integral.mono fun k h v hv => by simpa [-coe_units_inv] using (h _ hv).2
  have fits : A.Fits n (G.localize A.a) G := ⟨fun x hx => (bounded x hx).1, rfl⟩
  have fits' : A.Fits n (G.localize A.a) (G.comap u.val) :=
    ⟨fun x hx => by simpa [mul_assoc, -coe_units_inv] using (Near.comap G u).conj (bounded x hx).2,
      Set.Subset.antisymm (localize_subset back.exists) (localize_subset forth.exists)⟩
  obtain ⟨_, finite⟩ := exists_near u
  exact ⟨fits', fits.path fits' (by simpa using ((near.symm.trans finite).trans near).trans (Near.comap G u).symm)
    forth back⟩

end Action
end ShiftConjugacy.Arithmetic
