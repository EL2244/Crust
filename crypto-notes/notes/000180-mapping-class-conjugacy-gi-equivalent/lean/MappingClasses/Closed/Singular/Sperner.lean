import MappingClasses.Closed.Singular.Spinning

/-!
# Sperner's lemma in the tree of a curve

The regions between the walls over `ℓ` form a tree. The *corners* of a region are the values of `spin`, one end of each
of its walls. Cut the circle into three arcs, and walk in the tree towards an arc in which the present region has no
corner. An arc in which it does have a corner is not lost on the way (`Outer.exists_sees`). So two such walks lead to a
region with a corner in each of the three.
-/

noncomputable section

namespace MappingClasses.Singular

open Equiv Triangulation

variable {T : Triangulation} [T.IsClosed] {ℓ : Chord} {V : Set (Perm Cusp)} {β φ : Perm Cusp} {p : Cusp}
  {y z : T.Circle} {S C : Set T.Circle}

namespace Outer

variable (h : Outer T ℓ V)
include h

/-- A lift that keeps a wall of the region commutes with spinning. -/
theorem spin_apply (hφ : IsLift T T φ) (keeps : Preserves φ (T.pushOffs ℓ)) (hβ : β ∈ walls V) (fixed : φ * β * φ⁻¹ = β)
    (p : Cusp) : spin T V (φ p) = T.filled φ (spin T V p) := by
  have same : conjSet φ V = V := by
    rw [((h.system.mem_walls_iff h.isRegion).1 hβ).2, conjSet_regionRight hφ.preservesOrder, preserves_iff.1 keeps,
      fixed]
  simpa only [same] using h.spin_conj (same.symm ▸ h) hφ p

/-- The corners of a region accumulate at the other end of each of its walls. -/
theorem exists_near (ne : z ≠ (spin T V p).rev) :
    ∃ q, spin T V q ≠ spin T V p ∧ Ccw (spin T V p).rev (spin T V q) z := by
  obtain ⟨d, hd, wall, left, e, -⟩ := h.exists_beside p
  have arc := h.1.of_mem_arcs hd
  obtain ⟨q, hq⟩ := arc.isCurve_beside.isHyperbolic.exists_right
  have other := mt (h.spin_eq_iff wall left).1 hq
  have side := (h.facing other).1.trans (h.facing other).2
  by_cases far : ¬ Ccw (spin T V p).rev z (spin T V p)
  · exact ⟨q, other, by by_picture [side, far, ne]⟩
  obtain ⟨n, near⟩ := Circle.exists_ccw_pow_push (x := (spin T V p).rev) (y := spin T V q) (z := z)
    (by simpa [Circle.side, Circle.rev_rev]) (by simpa [Circle.side, Circle.rev_rev] using far)
  obtain ⟨r, eq⟩ : ∃ r, spin T V r = ((spin T V p).rev.push ^ n) (spin T V q) := by
    clear near
    induction n with
    | zero => exact ⟨q, rfl⟩
    | succ n ih =>
      obtain ⟨r, eq⟩ := ih
      have mem := inv_mem arc.beside_mem
      refine ⟨(T.beside d)⁻¹ r, ?_⟩
      rw [h.spin_apply (.of_mem mem) (h.system.preserves mem) wall (by simp), pow_succ', Perm.mul_apply, ← eq,
        filled_of_mem mem, push_inv arc.beside_mem, Circle.push_rev, e, arc.push_wall arc.beside_mem arc.beside_apply]
  rw [← eq] at near
  exact ⟨r, (near.trans (not_not.1 far)).ne₂₃, near⟩

/-- Every wall over `ℓ` is a wall of the region, or lies behind one. -/
theorem exists_behind (hz : z ∈ (T.point ℓ).walls) :
    ∃ y, (y = z ∨ y = z.rev) ∧ ∃ p, spin T V p = y ∨ (spin T V p).Nested y := by
  rw [← Circle.walls_eq (h.spin_mem_walls ⊤)] at hz
  have key {y : T.Circle} (hy : y ∈ (spin T V ⊤).walls) (facing : (spin T V ⊤).rev.Facing y) :
      ∃ p, spin T V p = y.rev ∨ (spin T V p).Nested y.rev := by
    obtain ⟨t, adjacent, behind⟩ :=
      Circle.exists_adjacent ((Circle.walls_eq (Circle.rev_mem_walls (spin T V ⊤).self_mem_walls)).symm ▸ hy) facing
    obtain ⟨-, p, e⟩ := (h.adjacent_iff (z := t.rev)).1 (by rwa [Circle.rev_rev])
    refine ⟨p, e ▸ behind.imp (congrArg _) fun k => ?_⟩
    simp only [Circle.Nested, Circle.rev_rev]
    by_picture [k]
  obtain k | k | k | k : (spin T V ⊤ = z ∨ (spin T V ⊤).Nested z) ∨ (spin T V ⊤ = z.rev ∨ (spin T V ⊤).Nested z.rev) ∨
      (spin T V ⊤).rev.Facing z ∨ (spin T V ⊤).rev.Facing z.rev := by
    have flip (x y : T.Circle) : x.rev = y → x = y.rev := Circle.rev_eq_iff.1
    have flip' := flip (spin T V ⊤) z.rev
    simp only [Circle.Nested, Circle.Facing, Circle.rev_rev] at flip' ⊢
    by_picture [Circle.not_transverse_of_mem_walls hz, flip (spin T V ⊤) z, flip', z.rev_ne, (spin T V ⊤).rev_ne]
  · exact ⟨z, .inl rfl, ⊤, k⟩
  · exact ⟨_, .inr rfl, ⊤, k⟩
  · exact ⟨_, .inr rfl, key hz k⟩
  · exact ⟨_, .inl z.rev_rev, key (Circle.rev_mem_walls hz) k⟩

end Outer

/-- **The walk** from a region to a wall `y` that lies behind one of its walls, as a principle of induction: a property
that survives each step towards `y` holds for a region that has the corner `y`. -/
theorem Outer.walk {P : Set (Perm Cusp) → Prop} (h : Outer T ℓ V) (hy : y ∈ (T.point ℓ).walls)
    (behind : spin T V p = y ∨ (spin T V p).Nested y) (start : P V)
    (step : ∀ V V' p p', Outer T ℓ V → Outer T ℓ V' → spin T V' p' = (spin T V p).rev →
      (spin T V p).Nested y → P V → P V') :
    ∃ V p, Outer T ℓ V ∧ spin T V p = y ∧ P V := by
  induction hN : {t ∈ (T.point ℓ).walls | (spin T V p).Nested t ∧ (t = y ∨ t.Nested y)}.ncard
    using Nat.strongRecOn generalizing V p with
  | _ N ih =>
  obtain e | nested := behind
  · exact ⟨V, p, h, e, start⟩
  obtain ⟨V', p', h', across⟩ := exists_outer h.1 (Circle.rev_mem_walls (h.spin_mem_walls p))
  obtain ⟨y', same, q, next⟩ := h'.exists_behind hy
  obtain ⟨closer, next⟩ : (spin T V p).Nested (spin T V' q) ∧ (spin T V' q = y ∨ (spin T V' q).Nested y) := by
    have facing := h'.facing (p := p') (q := q)
    have flip (z : T.Circle) : spin T V' q = z → (spin T V' q).rev = z.rev := congrArg _
    have back := flip (spin T V p).rev
    replace flip := flip y'
    obtain rfl | rfl := same <;> simp only [across, Circle.Nested, Circle.rev_rev] at facing next back flip <;>
      by_picture [nested, next, facing, back, flip]
  refine ih _ (hN ▸ Set.ncard_lt_ncard ⟨fun t ht => ⟨ht.1, by by_picture [closer, ht.2.1], ht.2.2⟩,
    fun sub => not_ccw_self_left (sub ⟨h'.spin_mem_walls q, closer, next⟩).2.1.1⟩ ?_) h' next
    (step V V' p p' h h' across nested start) rfl
  rw [← Circle.walls_eq (h.spin_mem_walls p)] at hy ⊢
  exact ((Circle.finite_nested hy).insert y).subset fun t ht => ht.2.2.imp_right fun k => ⟨ht.1, ht.2.1, k⟩

/-- The region `V` has a corner in `S`. -/
def Sees (V : Set (Perm Cusp)) (S : Set T.Circle) : Prop := ∃ p, spin T V p ∈ S

/-- The set `S` is an arc of the circle. -/
def IsInterval (S : Set T.Circle) : Prop := ∀ a ∈ S, ∀ b ∈ S, ∀ x ∉ S, ∀ y ∉ S, ¬ Linked a b x y

/-- The set `S` continues past every end of a wall over `ℓ` that it contains. -/
def Continues (ℓ : Chord) (S : Set T.Circle) : Prop :=
  ∀ z ∈ S, z ∈ (T.point ℓ).walls → ∃ z', z' ≠ z ∧ ∀ t, Ccw z t z' → t ∈ S

theorem Outer.sees_of_rev_mem (h : Outer T ℓ V) (hS : Continues ℓ S) (mem : (spin T V p).rev ∈ S) : Sees V S :=
  let ⟨_, ne, inside⟩ := hS _ mem (Circle.rev_mem_walls (h.spin_mem_walls p))
  (h.exists_near ne).imp fun _ k => inside _ k.2

/-- **One more arc can be gained without losing its neighbours.** Some region has a corner in `C`, and in every arc `S`
next to `C` in which `V` has one. -/
theorem Outer.exists_sees (h : Outer T ℓ V) (hC : Continues ℓ C) (hz : z ∈ (T.point ℓ).walls) (mem : z ∈ C) :
    ∃ V', Outer T ℓ V' ∧ Sees V' C ∧ ∀ S, Continues ℓ S → IsInterval (S ∪ C) → Sees V S → Sees V' S := by
  by_contra none
  obtain ⟨y, same, p, behind⟩ := h.exists_behind hz
  obtain ⟨V', q, h', rfl, kept⟩ := h.walk
    (P := fun V' => ∀ S, Continues ℓ S → IsInterval (S ∪ C) → Sees V S → Sees V' S)
    (same.elim (· ▸ hz) (· ▸ Circle.rev_mem_walls hz)) behind (fun _ _ _ => id)
    fun W W' p p' k k' across nested kept S hS arc seen => by
      by_contra lost
      have unseen : ¬ Sees W C := fun seen => none ⟨W, k, seen, kept⟩
      obtain ⟨q, hq⟩ := kept S hS arc seen
      have outside : spin T W p ∉ S := fun mem =>
        lost (k'.sees_of_rev_mem (p := p') hS (by rwa [across, Circle.rev_rev]))
      -- The wall between the two regions would separate a point of `S` from one of `C`, and have no end in either.
      refine arc _ (.inl hq) z (.inr mem) (spin T W p) (not_or_intro outside fun mem => unseen ⟨p, mem⟩)
        (spin T W p).rev (not_or_intro (fun mem => lost ⟨p', across ▸ mem⟩) (mt (k.sees_of_rev_mem hC) unseen)) ?_
      have facing := k.facing (p := p) (q := q) fun e => outside (e ▸ hq)
      obtain rfl | rfl := same <;> simp only [Circle.Nested, Circle.rev_rev] at nested <;> by_picture [facing, nested]
  refine none ⟨V', h', ?_, kept⟩
  obtain e | e := same
  exacts [⟨q, e ▸ mem⟩, h'.sees_of_rev_mem (p := q) hC (by rwa [e, Circle.rev_rev])]

end MappingClasses.Singular
