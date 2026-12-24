import MappingClasses.Closed.Periodic.Small

/-!
# The orbit of a curve

The lifts of the powers of a periodic class fall into finitely many cosets of the fundamental group. So the images of a
curve are finitely many curves.
-/

noncomputable section

namespace MappingClasses

open Equiv Triangulation

namespace Lines

variable {T : Triangulation} [T.IsClosed] {f : Perm Cusp} {g : Perm T.Circle} {x y ℓ : T.Circle} {q : ℕ}

omit [T.IsClosed] in
theorem pi_le_extended : T.pi ≤ T.extended f := fun _ h => Subgroup.subset_closure (.inr h)

omit [T.IsClosed] in
theorem pow_mem_extended (j : ℕ) : T.act f ^ j ∈ T.extended f := pow_mem (Subgroup.subset_closure (.inl rfl)) j

omit [T.IsClosed] in
theorem self_mem_lines : ℓ ∈ T.lines f ℓ := ⟨1, one_mem _, .inl rfl⟩

/-- The `q`-th power of the class `f` is trivial on the closed surface. -/
structure HasPeriod (T : Triangulation) (f : Perm Cusp) (q : ℕ) : Prop where
  isLift : IsLift T T f
  pos : 0 < q
  mem : T.act f ^ q ∈ T.pi

namespace HasPeriod

variable (P : HasPeriod T f q)
include P

theorem le_mod : T.extended f ≤ T.mod :=
  (Subgroup.closure_le _).2 (Set.insert_subset (act_mem_mod P.isLift) pi_le_mod)

/-- The first `q` powers represent all cosets of the fundamental group in `Ĝ`. -/
theorem exists_eq_mul_pow (hg : g ∈ T.extended f) : ∃ j < q, ∃ p ∈ T.pi, g = p * T.act f ^ j := by
  have normalizes : Subgroup.zpowers (T.act f) ≤ Subgroup.normalizer T.pi :=
    Subgroup.le_normalizer_iff.2 fun _ h _ => conj_mem_pi (Subgroup.zpowers_le.2 (act_mem_mod P.isLift) h)
  rw [extended, ← Set.union_singleton, Subgroup.closure_union, Subgroup.closure_eq, ← Subgroup.zpowers_eq_closure] at hg
  obtain ⟨p, hp, _, ⟨k, rfl⟩, rfl⟩ := (T.pi.coe_mul_of_right_le_normalizer_left _ normalizes).subset hg
  refine ⟨k.natMod q, Int.natMod_lt P.pos.ne', _, mul_mem hp (zpow_mem P.mem (k / q)), ?_⟩
  rw [mul_assoc, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add, Int.natMod,
    Int.toNat_of_nonneg (k.emod_nonneg (mod_cast P.pos.ne')), Int.mul_ediv_add_emod]

/-- The `q`-th power of any member of `Ĝ` is a loop. -/
theorem pow_mem_pi (hg : g ∈ T.extended f) : g ^ q ∈ T.pi := by
  obtain ⟨j, -, p, hp, eq⟩ := P.exists_eq_mul_pow hg
  have all (n : ℕ) : g ^ n * ((T.act f ^ j) ^ n)⁻¹ ∈ T.pi := by
    induction n with
    | zero => simp
    | succ n ih =>
      convert mul_mem hp (conj_mem_pi (P.le_mod (pow_mem_extended j)) ih) using 1
      rw [pow_succ', pow_succ' (T.act f ^ j)]
      simp [eq, mul_assoc]
  simpa [← pow_mul, mul_comm j] using mul_mem (all q) (pow_mem P.mem j)

theorem mem_lines_iff : x ∈ T.lines f ℓ ↔ ∃ j < q, x ∈ ((T.act f ^ j) ℓ).walls := by
  have rev (j : ℕ) := Circle.rev_apply (P.le_mod (pow_mem_extended j)) ℓ
  constructor
  · rintro ⟨g, hg, h⟩
    obtain ⟨j, lt, p, hp, rfl⟩ := P.exists_eq_mul_pow hg
    exact ⟨j, lt, p, hp, rev j ▸ h⟩
  · rintro ⟨j, -, p, hp, h⟩
    exact ⟨_, mul_mem (pi_le_extended hp) (pow_mem_extended j), by rwa [rev] at h⟩

/-- The images of a curve are finitely many curves. -/
theorem fewCurves (ℓ : T.Circle) : FewCurves (T.lines f ℓ) :=
  ⟨(Finset.range q).image fun j => (T.act f ^ j) ℓ, by ext; simp [P.mem_lines_iff]⟩

end HasPeriod

omit [T.IsClosed] in
theorem apply_mem_lines (hg : g ∈ T.extended f) : g x ∈ T.lines f ℓ ↔ x ∈ T.lines f ℓ := by
  have half {g : Perm T.Circle} {x : T.Circle} (hg : g ∈ T.extended f) : x ∈ T.lines f ℓ → g x ∈ T.lines f ℓ :=
    fun ⟨_, hh, eq⟩ => ⟨_, mul_mem hg hh, eq.imp (congrArg g) (congrArg g)⟩
  exact ⟨fun h => by simpa using half (inv_mem hg) h, half hg⟩

/-- If a curve has few crossings with its images, then so have any two of the images with each other. -/
theorem HasPeriod.crossesAtMost (P : HasPeriod T f q) {n : ℕ} (few : ∀ g ∈ T.extended f, ℓ.CrossesAtMost (g ℓ) n)
    (hx : x ∈ T.lines f ℓ) (hy : y ∈ T.lines f ℓ) : x.CrossesAtMost y n := by
  obtain ⟨g, hg, eq⟩ := hx
  have mod := P.le_mod hg
  obtain ⟨j, -, mem⟩ := P.mem_lines_iff.1 ((apply_mem_lines (inv_mem hg)).2 hy)
  obtain ⟨L, short, listed⟩ := few _ (pow_mem_extended j)
  have moved (z : T.Circle) (hz : z ∈ y.walls) (follows : z.Follows (g ℓ)) : ∃ k, slide (g ℓ) k z ∈ L.map g := by
    obtain ⟨z, rfl⟩ := g.surjective z
    refine (listed z ?_ ((follows_map mod).1 follows)).imp fun k hk => slide_map mod ▸ List.mem_map_of_mem hk
    rw [← Circle.walls_eq mem, ← Circle.apply_mem_walls_apply mod]
    simpa using hz
  rcases eq with rfl | rfl
  · exact ⟨L.map g, by simpa, moved⟩
  rw [← Circle.rev_apply mod]
  refine ⟨(L.map g).map Circle.rev, by simpa, fun z hz follows => ?_⟩
  obtain ⟨k, hk⟩ := moved z.rev (Circle.rev_mem_walls hz) (by by_picture [back (g ℓ), back z, follows])
  exact ⟨-k, List.mem_map.2 ⟨_, hk, show _ = slide .. by simp [rev_slide, slide_along_rev]⟩⟩

end Lines

end MappingClasses
