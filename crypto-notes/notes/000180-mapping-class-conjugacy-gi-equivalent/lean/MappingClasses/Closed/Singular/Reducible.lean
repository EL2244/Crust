import MappingClasses.Closed.Singular.Stabilization
import MappingClasses.Closed.Singular.Sperner
import MappingClasses.Closed.Pieces.Systems
import MappingClasses.Leaf.Steady
import MappingClasses.Pieces.Existence
import MappingClasses.Pieces.Tight

/-!
# A reducing curve carries a principal lift

This lets the search for singular points find reducing curves as well, and so replaces Lemma 8.6.

A lift that fixes a wall acts on the piece beside it, which is a punctured surface with a puncture in the place of the
wall. It turns about that puncture by a rational angle with a small denominator (`Leaf/Steady`). So a small power,
corrected by a translation along the wall, turns by the angle zero, and none of its iterates moves a cusp by a whole
turn. Every stretch of three turns is then a trap.
-/

noncomputable section

namespace MappingClasses.Singular

open Equiv Triangulation

variable {T : Triangulation} [T.IsClosed] {g ψ : Perm T.Circle} {x : T.Circle}

omit [T.IsClosed] in
/-- A map that fixes `x` is principal if, seen from `x`, no power of it takes a point of the sequence `t` as far as the
next. -/
theorem isPrincipal_of_slow (hψ : PreservesOrder ψ) (t : ℕ → T.Circle) (fixed : ∀ n : ℤ, (ψ ^ n) x = x)
    (slow : ∀ j (n : ℤ), Ccw x ((ψ ^ n) (t j)) (t (j + 1))) : IsPrincipal ψ := by
  have lt (i j : ℕ) (h : i < j := by omega) : Ccw x (t i) (t j) := by
    induction h with
    | refl => exact slow i 0
    | step _ ih => exact ih.trans (slow _ 0)
  have ccw (i j k : ℕ) (h : i < j ∧ j < k := by omega) : Ccw (t i) (t j) (t k) := by by_picture [lt i j, lt j k]
  have traps (j : ℕ) : Traps ψ (t j) (t (j + 1 + 1 + 1)) := by
    refine ⟨t (j + 1), t (j + 1 + 1), (lt _ _).ne₂₃, fun z between n => ?_⟩
    have lo := hψ.zpow n (slow j (-n))
    rw [fixed, ← Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Perm.one_apply] at lo
    have order := hψ.zpow n (lt (j + 1) (j + 1 + 1))
    rw [fixed] at order
    rw [← zpow_natCast]
    by_picture [lo, order, hψ.zpow n between, slow (j + 1 + 1) n]
  exact ⟨_, _, _, _, _, _, ⟨ccw 0 4 8, ccw 0 3 4, ccw 4 7 8, (ccw 0 8 11).rotate⟩, traps 0, traps 4, traps 8⟩

/-- Spinning embeds the cusps of an outer piece in the circle of the closed surface. -/
theorem Outer.exists_factor {ℓ : Chord} {V : Set (Perm Cusp)} {Y : Triangulation} {c : Cusp → Cusp} (h : Outer T ℓ V)
    (piece : T.IsPiece (T.pushOffs ℓ) Y c) (region : regionOf (T.pushOffs ℓ) c = V) :
    ∃ w : Cusp → T.Circle, PreservesOrder w ∧ ∀ p, w (c p) = spin T V p := by
  have same {p p' : Cusp} : spin T V p = spin T V p' ↔ c p = c p' := by
    obtain ⟨d, -, wall, left, -⟩ := h.exists_beside p'
    obtain ⟨z, e⟩ := (piece.mem_walls_iff (h.isRegion.subset wall.1)).1 (region ▸ wall)
    rw [h.spin_eq_iff wall left, ← e, show c p' = z from e.ge left]
    rfl
  obtain ⟨w, hw⟩ : ∃ w : Cusp → T.Circle, ∀ p, w (c p) = spin T V p :=
    ⟨fun z => spin T V (piece.surjective z).choose, fun p => same.2 (piece.surjective _).choose_spec⟩
  refine ⟨w, ?_, hw⟩
  simp only [PreservesOrder, piece.surjective.forall₃ (p := fun a b c => Ccw a b c → Ccw (w a) (w b) (w c)), hw]
  exact fun _ _ _ o =>
    h.reflectsOrder.ccw_of_ne (piece.ccw o) (mt same.1 o.ne₁₂) (mt same.1 o.ne₂₃) (mt same.1 o.ne₁₃.symm)

omit [T.IsClosed] in
private theorem map_zpow_apply (w : Cusp → T.Circle) {v : Perm Cusp} (acts : Function.Semiconj w v ψ) :
    ∀ (n : ℤ) (z : Cusp), w ((v ^ n) z) = (ψ ^ n) (w z)
  | (n : ℕ) => acts.iterate_right n
  | .negSucc n => (acts.iterate_right (n + 1)).inverses_right (v ^ (n + 1)).right_inv (ψ ^ (n + 1)).left_inv

/-- If `g` fixes a wall, then a small power of it, corrected by a translation along the wall, is principal. The bound on
the exponent is quadratic in `T.size`. -/
theorem exists_principal_of_fixes (hg : g ∈ T.mod) (fixed : g x = x) :
    ∃ q, 0 < q ∧ q ≤ Leaf.iterations T.size ∧ ∃ k : ℤ, IsPrincipal (x.push ^ k * g ^ q) := by
  have arc := x.isArc
  obtain ⟨φ, hφ, still, rfl⟩ : ∃ φ, IsLift T T φ ∧ φ • x.chord = x.chord ∧ T.act φ = g := by
    obtain ⟨φ, hφ, -, rfl⟩ := mem_mod_iff.1 hg
    obtain ⟨δ, hδ, e⟩ := sameArc_iff.1 ((point_eq_point_iff (arc.map hφ) arc).1 (by rwa [← act_apply hφ, point_chord]))
    exact ⟨δ * φ, hφ.deck_mul hδ, e, act_deck_mul hδ hφ⟩
  obtain ⟨V, h, wall⟩ : ∃ V, Outer T x.chord V ∧ T.beside x.chord ∈ walls V := ⟨_, ⟨arc, _, self_mem_arcs _, rfl⟩,
    arc.isCurveSystem_pushOffs.mem_walls_regionRight (arc.beside_mem_pushOffs (self_mem_arcs _))⟩
  have keeps := arc.preserves_pushOffs_of_act_eq hφ (by rwa [point_chord])
  have commutes : φ * T.beside x.chord * φ⁻¹ = T.beside x.chord := by rw [← arc.beside_smul hφ, still]
  -- The restriction `u` to the piece fixes the cusp `y` that stands for the wall.
  obtain ⟨Y, c, piece, tight, region⟩ := h.system.exists_piece_region h.isRegion
  obtain ⟨y, fibre⟩ := (piece.mem_walls_iff (h.isRegion.subset wall.1)).1 (region ▸ wall)
  obtain ⟨u, induces, hy⟩ := piece.exists_induces_of_keeps hφ keeps fibre fun p => by
    simpa only [commutes] using apply_mem_leftOf_conj (γ := T.beside x.chord) hφ.preservesOrder
  have around := piece.induces_loop_of_side (h.isRegion.subset wall.1) fibre
  have hu : Leaf.Fixes Y y u := ⟨piece.isLift piece hφ induces, hy⟩
  -- It turns about `y` by `k / q` of a turn.
  obtain ⟨q, pos, le, k, turns⟩ := hu.exists_turns
  have steady := (hu.steady_iff pos).2 turns
  have smaller : Y.size ≤ T.size := by
    simpa [piece.card_edgesIn_of_isTight tight] using Finset.card_le_univ (T.edgesIn c)
  refine ⟨q, pos, le.trans (by unfold Leaf.iterations Leaf.wedges; gcongr), -k, ?_⟩
  -- The cusps of the piece sit on the circle, in the same order and with the same action.
  obtain ⟨w, order, hw⟩ := h.exists_factor piece region
  have acts := map_zpow_apply w (v := Y.loop y ^ (-k) * u ^ q) (ψ := x.push ^ (-k) * T.act φ ^ q) fun z => by
    rw [Perm.mul_apply, ← zpow_natCast u, map_zpow_apply w (ψ := x.push), map_zpow_apply w (ψ := T.act φ), zpow_natCast,
      Perm.mul_apply] <;> refine piece.surjective.forall.2 fun p => ?_
    · rw [← induces, hw, hw, h.spin_apply hφ keeps wall commutes, filled_of_apply_top (congrArg Prod.fst still)]
    · rw [← around, hw, hw, h.spin_apply (.of_mem arc.beside_mem) (h.system.preserves arc.beside_mem) wall (by simp),
        filled_of_mem arc.beside_mem, ← arc.push_wall arc.beside_mem arc.beside_apply, wall_chord]
  -- No iterate takes a cusp `z`, or one of its translates around `y`, as far as the next translate.
  obtain ⟨z, edge⟩ := exists_farey y
  refine isPrincipal_of_slow (x := w y)
    (preservesOrder_of_mem_mod (mul_mem (zpow_mem (pi_le_mod x.push_mem_pi) _) (pow_mem hg _)))
    (fun j => w ((Y.loop y ^ (j : ℤ)) z)) (fun n => by rw [← acts, (steady.zpow n).apply_eq]) fun j n => ?_
  rw [← acts, Nat.cast_succ, ← Leaf.apply_zpow]
  exact order (steady.slow (((Leaf.Fixes.loop Y y).zpow j).apply_ne edge.ne.symm).symm n)

end MappingClasses.Singular
