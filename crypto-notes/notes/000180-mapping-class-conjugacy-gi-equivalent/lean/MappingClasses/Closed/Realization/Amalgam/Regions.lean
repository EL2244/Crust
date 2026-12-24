import MappingClasses.Closed.Periodic.Cut.Centres
import MappingClasses.Closed.Realization.Amalgam.Handles
import MappingClasses.Closed.Realization.Amalgam.Roots
import MappingClasses.Closed.Realization.Standard

/-!
# The lifts that preserve a region

A region between disjoint walls covers a piece, and its walls stand for the cusps of the piece. The lifts that preserve
the region act on these cusps as the lifts of the powers of one periodic class, the first-return map. So the theory of
punctured surfaces gives them a standard system of generators. If no lift is a rotation, then the holes are the orbits
of walls.
-/

noncomputable section

namespace MappingClasses

open Equiv Triangulation Lines Orbifold

namespace Amalgam

/-- A homomorphism on a subgroup can be continued to all of its cosets. -/
private theorem exists_equivariant {O G H : Type} [Group O] [Group G] [Group H] {ι : O →* G}
    (inj : Function.Injective ι) (φ : O →* H) : ∃ Φ : G → H, ∀ g a, Φ (g * ι a) = Φ g * φ a := by
  obtain ⟨_, cosets, -⟩ := ι.range.exists_isComplement_left 1
  let e := MonoidHom.ofInjective inj
  have moved (g a) : (cosets.equiv (g * ι a)).2 = (cosets.equiv g).2 * e a :=
    congrArg Prod.snd (cosets.equiv_mul_right g (e a))
  exact ⟨fun g => φ (e.symm (cosets.equiv g).2), fun g a => by simp only [moved, map_mul, e.symm_apply_apply]⟩

variable {T : Triangulation} {G : Subgroup (Perm T.Circle)} {W B : Set T.Circle} {σ : Shape} {S : Letter → G}
  {wall : ℕ → T.Circle}

/-- `S` is a standard system of generators for the stabilizer in `G` of the region that has the walls `B`. The hole `j`
lies under `wall j`. -/
structure PresentsRegion (W B : Set T.Circle) (σ : Shape) (S : Letter → G) (wall : ℕ → T.Circle) : Prop where
  bounds : BoundsRegion W B
  relator : σ.relator S = 1
  mapsTo : ∀ l ∈ σ.letters, Set.MapsTo (S l).1 B B
  generates : ∀ K : Subgroup G, (∀ l ∈ σ.letters, S l ∈ K) → ∀ g : G, ∀ w ∈ B, g.1 w ∈ B → g ∈ K
  /-- There is no other relation. -/
  exists_equivariant : ∀ {H : Type} [Group H] (S' : Letter → H), σ.relator S' = 1 →
    ∃ Φ : G → H, ∀ l ∈ σ.letters, Steps Φ (S l) (S' l)
  wall_mem : ∀ j ∈ σ.holes, wall j ∈ B
  isRoot : ∀ j ∈ σ.holes, IsRoot (wall j) (S (.x j))
  existsUnique : ∀ w ∈ B, ∃! j, j ∈ σ.holes ∧ ∃ g : G, g.1 w = wall j

variable [T.IsClosed]

theorem PresentsRegion.conj (h : PresentsRegion W B σ S wall) (t : G) (mod : t.1 ∈ T.mod)
    (invariant : ∀ w, t.1 w ∈ W ↔ w ∈ W) :
    PresentsRegion W (t.1 '' B) σ (fun l => t * S l * t⁻¹) fun j => t.1 (wall j) where
  bounds := h.bounds.image (preservesOrder_of_mem_mod mod) (Circle.rev_apply mod) invariant
  relator := by simpa [h.relator] using (σ.map_relator (S := S) (MulAut.conj t).toMonoidHom).symm
  mapsTo l hl := by rintro _ ⟨w, hw, rfl⟩; exact ⟨_, h.mapsTo l hl hw, by simp⟩
  generates K mem g := by
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, eq⟩
    simpa [mul_assoc] using
      h.generates (K.comap (MulAut.conj t).toMonoidHom) mem (t⁻¹ * g * t) v hv (by simpa [← eq] using hw)
  exists_equivariant S' relator :=
    let ⟨Φ, hΦ⟩ := h.exists_equivariant S' relator
    ⟨fun g => Φ (g * t), fun l hl g => by simp [← hΦ l hl _, mul_assoc]⟩
  wall_mem j hj := ⟨_, h.wall_mem j hj, rfl⟩
  isRoot j hj := (h.isRoot j hj).conj t mod
  existsUnique := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨j, ⟨hj, g, eq⟩, unique⟩ := h.existsUnique w hw
    exact ⟨j, ⟨hj, t * g * t⁻¹, by simp [eq]⟩, fun k ⟨hk, g, eq⟩ => unique k ⟨hk, t⁻¹ * g * t, by simp [eq]⟩⟩

variable {f : Perm Cusp} {q : ℕ} (period : HasPeriod T f q) (invariant : ∀ g ∈ T.extended f, ∀ w, g w ∈ W ↔ w ∈ W)
  (free : ∀ ψ ∈ T.extended f, IsOfFinOrder ψ → ψ = 1) {I E : Type} {piece : I → Triangulation} {pieceOf : E → I}
  {cusp : E → Cusp} {opp : E → E} (C : ClosedCut T W piece pieceOf cusp opp) (i : I)
include period

/-- The lifts that preserve a region restrict to lifts of the powers of the first-return map of its piece. -/
private theorem exists_firstReturn : ∃ u, IsLift (piece i) (piece i) u ∧ (piece i).IsPeriodic u ∧
    ∀ v, v ∈ (piece i).overgroup u ↔ ∃ g ∈ T.extended f, Permutes C i g v := by
  classical
  have mem {p} (hp : p ∈ T.pi) (n : ℕ) : p * T.act f ^ n ∈ T.extended f :=
    mul_mem (pi_le_extended hp) (pow_mem_extended n)
  have returns : ∃ n, 0 < n ∧ ∃ p ∈ T.pi, ∃ u, Permutes C i (p * T.act f ^ n) u :=
    ⟨q, period.pos, _, inv_mem period.mem, 1, fun _ => by simp⟩
  obtain ⟨pos, p, hp, u, first⟩ := Nat.find_spec returns
  obtain ⟨φ, hφ, -, act⟩ := mem_mod_iff.1 (period.le_mod (mem hp (Nat.find returns)))
  have hu := (C.restricts_of_walls C (i := i) (j := i) (u := u) (b := 1) hφ fun r => by
    rw [hφ.circle_eq_act, act]; exact first r).isLift
  have periodic : (piece i).IsPeriodic u := ⟨q, period.pos, ((first.pow q).of_mem_pi (period.pow_mem_pi (mem hp _))).1⟩
  refine ⟨u, hu, periodic, fun v => ⟨fun hv => ?_, ?_⟩⟩
  · obtain ⟨j, -, deck⟩ := periodic.exists_lt_order hu hv
    exact ⟨_, mul_mem (pi_le_extended (C.chart i _).2) (pow_mem (mem hp _) j),
      inv_mul_cancel_right v (u ^ j) ▸ Permutes.mul (C.chart_wall deck) (first.pow j)⟩
  rintro ⟨g, hg, h⟩
  obtain ⟨n, -, r, hr, rfl⟩ := period.exists_eq_mul_pow hg
  clear hg
  induction n using Nat.strong_induction_on generalizing r v with | _ n ih
  obtain rfl | positive := n.eq_zero_or_pos
  · exact deck_le_overgroup (h.of_mem_pi (by simpa using hr)).1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.find_min' returns ⟨positive, r, hr, v, h⟩)
  have shorter := ih k (by omega) (v * u⁻¹) _
    (mul_mem hr (conj_mem_pi (period.le_mod (pow_mem_extended k)) (inv_mem hp)))
    (by simpa [pow_add, mul_assoc] using h.mul first.inv)
  simpa using mul_mem shorter self_mem_overgroup

include invariant free

/-- The stabilizer of the chosen region over the piece `i` has a standard system. -/
private theorem exists_presentsRegion_range : ∃ (σ : Shape) (S : Letter → T.extended f) (wall : ℕ → T.Circle),
    PresentsRegion W (Set.range (C.wall i)) σ S wall := by
  obtain ⟨u, hu, periodic, mem_iff⟩ := exists_firstReturn period C i
  -- A lift that fixes all walls of the region has finite order, so lifts are determined by their restrictions.
  have unique {g g' : T.extended f} {v} (h : Permutes C i g.1 v) (h' : Permutes C i g'.1 v) : g = g' :=
    mul_inv_eq_one.1 <| Subtype.ext <| free _ (g * g'⁻¹).2 <| isOfFinOrder_iff_pow_eq_one.2 ⟨q, period.pos,
      Permutes.eq_one (C := C) (i := i) (by simpa using (h.mul h'.inv).pow q) (period.pow_mem_pi (g * g'⁻¹).2)⟩
  obtain ⟨ι, permutes⟩ : ∃ ι : (piece i).overgroup u →* T.extended f, ∀ a, Permutes C i (ι a).1 a.1 := by
    choose ι mem permutes using fun a : (piece i).overgroup u => (mem_iff a).1 a.2
    exact ⟨.mk' (fun a => ⟨ι a, mem a⟩) fun a b => unique (permutes (a * b)) ((permutes a).mul (permutes b)), permutes⟩
  have inj : Function.Injective ι := fun a b eq => Subtype.ext ((permutes a).unique (eq ▸ permutes b))
  have onto (g : T.extended f) {p r} (eq : g.1 (C.wall i p) = C.wall i r) : ∃ a, ι a = g ∧ a.1 p = r := by
    obtain ⟨φ, hφ, -, act⟩ := mem_mod_iff.1 (period.le_mod g.2)
    have circle (w) : hφ.circle w = g.1 w := act ▸ hφ.circle_eq_act w
    obtain ⟨v, walls⟩ := C.exists_walls C (b := 1) hφ (fun w => circle w ▸ invariant _ g.2 w) ((circle _).trans eq)
    have h : Permutes C i g.1 v := fun p => (circle _).symm.trans (walls p)
    exact ⟨⟨v, (mem_iff v).2 ⟨_, g.2, h⟩⟩, unique (permutes _) h, C.wall_injective i ((h p).symm.trans eq)⟩
  -- Carry a standard system over by `ι`. There is no torsion, so each hole is a puncture, under some cusp `tip j`.
  obtain ⟨σ, S, presents, holes, orbits, -⟩ := exists_presents_overgroup hu periodic
  choose! tip root using fun j hj => (holes j hj).2.resolve_left fun finite => (holes j hj).1 <|
    (map_eq_one_iff ι inj).1 (Subtype.ext (free _ (ι _).2 (((T.extended f).subtype.comp ι).isOfFinOrder finite)))
  refine ⟨σ, fun l => ι (S l), fun j => C.wall i (tip j), C.boundsRegion i,
    by rw [← Shape.map_relator, presents.relator, map_one], ?_, ?_, fun S' relator => ?_, fun j _ => ⟨_, rfl⟩,
    fun j hj => ⟨by rw [permutes, (root j hj).apply_eq], fun g fixed => ?_,
      (root j hj).exists_pow.imp fun n eq => ?_⟩, ?_⟩
  · rintro l - _ ⟨p, rfl⟩
    exact ⟨_, (permutes _ p).symm⟩
  · rintro K mem g _ ⟨p, rfl⟩ ⟨r, eq⟩
    obtain ⟨a, rfl, -⟩ := onto g eq.symm
    exact presents.mem (K := K.comap ι) mem a
  · obtain ⟨φ, hφ⟩ := presents.exists_hom S' relator fun j hj => by rw [(root j hj).orderOf_eq, pow_zero]
    exact (exists_equivariant inj φ).imp fun Φ hΦ l hl g => by rw [hΦ, hφ l hl]
  · obtain ⟨a, rfl, stays⟩ := onto g fixed
    exact ((root j hj).generates a stays).imp fun k eq => by rw [eq, map_zpow]
  · rw [← C.chart_loop]
    exact congrArg Subtype.val (unique (g := ι (S (.x j)) ^ n) (g' := ⟨_, pi_le_extended (C.chart i _).2⟩)
      (eq ▸ (permutes _).pow n) (C.chart_wall ((piece i).loop_mem (tip j))))
  · rintro _ ⟨p, rfl⟩
    obtain ⟨j, ⟨hj, a, ha, root'⟩, only⟩ := orbits p
    refine ⟨j, ⟨hj, ι ⟨a, ha⟩, (permutes _ p).trans (congrArg _ ?_)⟩, fun k ⟨hk, g, eq⟩ => ?_⟩
    · obtain ⟨n, eq⟩ := root'.exists_pow
      have fixed := eq ▸ Perm.pow_apply_eq_self_of_apply_eq_self (root j hj).apply_eq n
      by_contra ne
      have moves := ((piece i).isLoop_loop (a p)).ccw _ (Ne.symm ne)
      by_picture [fixed, moves]
    · obtain ⟨a, -, eq⟩ := onto g eq
      exact only k ⟨hk, a.1, a.2, eq ▸ root k hk⟩

/-- Every wall stands for a hole in a standard system for the region on its right. -/
theorem exists_presentsRegion (hW : T.IsWallSystem W) {w : T.Circle} (hw : w ∈ W) :
    ∃ (B : Set T.Circle) (σ : Shape) (S : Letter → T.extended f) (wall : ℕ → T.Circle),
      PresentsRegion W B σ S wall ∧ ∃ j ∈ σ.holes, wall j = w := by
  obtain ⟨_, _, _, pieceOf, cusp, _, C, -⟩ := hW.exists_closedCut hw
  obtain ⟨x, ⟨b, hb, rfl⟩, -⟩ := C.existsUnique w hw
  obtain ⟨σ, S, wall, h⟩ := exists_presentsRegion_range period invariant free C (pieceOf x)
  obtain ⟨j, ⟨hj, g, eq⟩, -⟩ := h.existsUnique _ ⟨cusp x, rfl⟩
  let t : T.extended f := ⟨b, pi_le_extended hb⟩ * g⁻¹
  exact ⟨_, σ, _, _, h.conj t (period.le_mod t.2) (invariant _ t.2), j, hj, congrArg b (Perm.inv_eq_iff_eq.2 eq.symm)⟩

end Amalgam

end MappingClasses
