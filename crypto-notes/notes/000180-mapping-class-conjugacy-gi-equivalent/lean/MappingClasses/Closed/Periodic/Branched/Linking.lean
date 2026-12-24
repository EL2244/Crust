import MappingClasses.Periodic.Counting.Flow
import MappingClasses.Periodic.Defs
import MappingClasses.Groups.Domain

/-!
# Homology of a surface with infinitely many punctures

Let `K` be a group of deck transformations that contains a power of each peripheral loop, and has infinitely many orbits
of cusps. By a *character* we mean a homomorphism from `K` to an abelian group. Counting crossings with a path from a
given puncture to a far one gives a character that, among finitely many peripheral loops, sees only the loop around that
puncture (`exists_character`). So these loops are independent in homology, and killing them creates no torsion
(`IsInfiniteCover.exists_lift`).

`Branched/Vertices` applies this to the quotient of the plane by a rotation.
-/

noncomputable section

namespace MappingClasses.Branched

open Equiv MulAction Triangulation

variable {Q : Triangulation} {K : Subgroup (Perm Cusp)} {γ κ : Perm Cusp} {p x y : Cusp}

/-- `χ` is a homomorphism on `K`. -/
def IsCharacter {M : Type} [AddCommGroup M] (K : Subgroup (Perm Cusp)) (χ : Perm Cusp → M) : Prop :=
  ∀ γ ∈ K, ∀ δ ∈ K, χ (γ * δ) = χ γ + χ δ

namespace IsCharacter

variable {M : Type} [AddCommGroup M] {χ : Perm Cusp → M} (h : IsCharacter K χ)
include h

theorem zpow (hγ : γ ∈ K) (k : ℤ) : χ (γ ^ k) = k • χ γ :=
  map_zpow (MonoidHom.mk' (fun γ : K => Multiplicative.ofAdd (χ γ.1)) fun γ δ => h _ γ.2 _ δ.2) ⟨γ, hγ⟩ k

theorem one : χ 1 = 0 := by simpa using h.zpow (one_mem K) 0

theorem inv (hγ : γ ∈ K) : χ γ⁻¹ = -χ γ := by simpa using h.zpow hγ (-1)

theorem conj (hκ : κ ∈ K) (hγ : γ ∈ K) : χ (κ * γ * κ⁻¹) = χ γ := by
  rw [h _ (mul_mem hκ hγ) _ (inv_mem hκ), h _ hκ _ hγ, h.inv hκ, add_neg_cancel_comm]

end IsCharacter

/-- A group of deck transformations is free, so its characters modulo `n` lift to the integers. We write the character
as a sum of jumps across edges, and lift each jump. -/
theorem IsCharacter.exists_lift {n : ℕ} {ρ : Perm Cusp → ZMod n} (hρ : IsCharacter K ρ) (le : K ≤ Q.deck) :
    ∃ χ : Perm Cusp → ℤ, IsCharacter K χ ∧ ∀ κ ∈ K, (χ κ : ZMod n) = ρ κ := by
  obtain ⟨D, next, shift⟩ : ∃ D : Cusp → Cusp → ZMod n, (∀ x y z, FareyTriangle x y z → D y z = D x y) ∧
      ∀ κ ∈ K, ∀ x y, Farey x y → D (κ x) (κ y) = ρ κ + D x y := by
    obtain ⟨F, -⟩ := Q.exists_isPolygon
    let part (γ : Perm Cusp) := γ * Classical.epsilon fun δ => γ * δ ∈ K
    have mem (γ) : part γ ∈ K := Classical.epsilon_spec (p := fun δ => γ * δ ∈ K) ⟨γ⁻¹, by simp⟩
    refine ⟨fun x y => ρ (part (Q.develop F.pairing x y)), fun x y z t => by simp only [F.isCocycle.develops.next t],
      fun κ hκ x y edge => ?_⟩
    simp only [F.isCocycle.develop_apply (le hκ) edge, F.holonomy_eq_self (le hκ), ← hρ κ hκ _ (mem _)]
    simp only [part, mul_assoc, K.mul_mem_cancel_left hκ]
  choose int cast using ZMod.intCast_surjective (n := n)
  let jump (x y : Cusp) : ℤ := if Q.under x y < Q.under y x then int (D y x - D x y) else -int (D x y - D y x)
  obtain ⟨Z, base, rev, same⟩ := farey_base.exists_rec (0 : ℤ) (fun x y s => s + jump x y) (fun _ _ s => s)
    (fun x y s edge => by
      have : Q.under y x ≠ Q.under x y := Q.under_rev edge ▸ Q.rev_ne _
      simp only [jump]
      split_ifs <;> omega) fun _ _ _ _ _ => rfl
  refine ⟨fun κ => Z (κ ⊤) (κ 0), fun κ hκ δ hδ => ?_, fun κ hκ => ?_⟩
  · have modular := deck_le_modular (le hκ)
    refine farey_base.induction (P := fun x y => Z (κ x) (κ y) = Z (κ ⊤) (κ 0) + Z x y) (by rw [base, add_zero])
      (fun x y edge ih => ?_) (fun x y z t ih => ?_) (farey_base.map (deck_le_modular (le hδ)))
    · simp only [rev _ _ edge, rev _ _ (edge.map modular), ih, jump, under_apply (le hκ), shift κ hκ _ _ edge,
        shift κ hκ _ _ edge.symm, add_sub_add_left_eq_sub, add_assoc]
    · rwa [same _ _ _ t, same _ _ _ (t.map modular)]
  · refine (farey_base.induction (P := fun x y => (Z x y : ZMod n) = D x y - D ⊤ 0) (by simp [base])
      (fun x y edge ih => ?_) (fun x y z t ih => ?_) (farey_base.map (deck_le_modular (le hκ)))).trans
      (by rw [shift κ hκ _ _ farey_base, add_sub_cancel_right])
    · simp [rev _ _ edge, ih, jump, cast]
    · rwa [same _ _ _ t, next _ _ _ t]

/-- The least power of the loop at `p` that lies in `K`. -/
def generator (Q : Triangulation) (K : Subgroup (Perm Cusp)) (p : Cusp) : Perm Cusp := Q.loop p ^ orderMod K (Q.loop p)

/-- `K` belongs to a cover of `Q` whose ends include infinitely many punctures, one under each cusp. -/
structure IsInfiniteCover (Q : Triangulation) (K : Subgroup (Perm Cusp)) : Prop where
  le : K ≤ Q.deck
  loops : ∀ p, ∃ n : ℕ, 0 < n ∧ Q.loop p ^ n ∈ K
  far : ∀ V : Finset Cusp, ∃ y, ∀ p ∈ V, p ∉ orbit K y

open Lefschetz in
/-- A path that turns about a cusp crosses only the edges that it passes there. -/
private theorem side_turn {G : Chord} {z : Cusp} (hy : Farey p y) (hz : Farey p z)
    (ccw : Ccw p y z) (hG : Farey G.1 G.2) (ne : side (p, z) G ≠ side (p, y) G) :
    G.1 = p ∧ Ccw p y G.2 ∧ ¬ Ccw p z G.2 ∨ G.2 = p ∧ Ccw p y G.1 ∧ ¬ Ccw p z G.1 := by
  have : ¬ (OnLeft (p, z) G ↔ OnLeft (p, y) G) := fun same => ne (by rw [side, side, same])
  simp only [OnLeft, Reaches] at this
  by_picture [ccw, hG.ne, hy.not_linked hG, hz.not_linked hG, this]

namespace IsInfiniteCover

variable (H : IsInfiniteCover Q K)
include H

theorem generator_eq (p : Cusp) :
    ∃ n : ℤ, 0 < n ∧ generator Q K p = Q.loop p ^ n ∧ ∀ k : ℤ, Q.loop p ^ k ∈ K ↔ n ∣ k :=
  ⟨orderMod K (Q.loop p), mod_cast (isLeast_orderMod (H.loops p)).1.1, rfl, fun _ => zpow_mem_iff_orderMod_dvd⟩

theorem generator_mem (p : Cusp) : generator Q K p ∈ K :=
  have ⟨n, _, eq, mem⟩ := H.generator_eq p
  eq ▸ (mem n).2 dvd_rfl

theorem exists_eq_zpow (hκ : κ ∈ K) (fixed : κ p = p) : ∃ k : ℤ, κ = generator Q K p ^ k := by
  obtain ⟨n, -, eq, mem⟩ := H.generator_eq p
  obtain ⟨k, rfl⟩ := exists_eq_zpow_loop (H.le hκ) fixed
  obtain ⟨c, rfl⟩ := (mem k).1 hκ
  exact ⟨c, by rw [eq, zpow_mul]⟩

theorem apply_generator_eq {M : Type} [AddCommGroup M] {χ : Perm Cusp → M} (hχ : IsCharacter K χ)
    (same : y ∈ orbit K x) : χ (generator Q K y) = χ (generator Q K x) := by
  obtain ⟨⟨κ, hκ⟩, (rfl : κ x = y)⟩ := same
  have same : orderMod K (κ * Q.loop x * κ⁻¹) = orderMod K (Q.loop x) := orderMod_congr fun n => by
    rw [conj_pow, K.mul_mem_cancel_right (inv_mem hκ), K.mul_mem_cancel_left hκ]
  rw [← hχ.conj hκ (H.generator_mem x), generator, generator, loop_deck_apply (H.le hκ), same, conj_pow]

open Classical Lefschetz in
/-- Counting crossings with the orbit of an edge gives a character that sees only the loops around its two ends. -/
private theorem exists_character_edge (edge : Farey x y) (apart : y ∉ orbit K x) : ∃ χ : Perm Cusp → ℤ,
    IsCharacter K χ ∧ χ (generator Q K x) = 1 ∧ χ (generator Q K y) = -1 ∧
      ∀ p, p ∉ orbit K x → p ∉ orbit K y → χ (generator Q K p) = 0 := by
  let C : Set Chord := {E | ∃ κ ∈ K, κ • (x, y) = E}
  have hC : ∀ E ∈ C, Farey E.1 E.2 := fun _ ⟨κ, hκ, eq⟩ => eq ▸ farey_smul (H.le hκ) edge
  have invariant {κ} (hκ : κ ∈ K) (M M' : Chord) : flow C (κ • M) (κ • M') = flow C M M' := by
    refine (finsum_eq_of_bijective (fun E : Chord => κ • E) (MulAction.bijective κ) fun E => ?_).symm
    refine if_congr ?_ ?_ rfl
    · exact ⟨fun ⟨γ, hγ, eq⟩ => ⟨κ * γ, mul_mem hκ hγ, by rw [mul_smul, eq]⟩,
        fun ⟨γ, hγ, eq⟩ => ⟨κ⁻¹ * γ, mul_mem (inv_mem hκ) hγ, by rw [mul_smul, eq, inv_smul_smul]⟩⟩
    · simp only [side_smul (preservesOrder_of_mem (H.le hκ))]
  have anywhere {κ} (hκ : κ ∈ K) {M : Chord} (hM : Farey M.1 M.2) : flow C (x, y) (κ • (x, y)) = flow C M (κ • M) := by
    have a := flow_add (E := (x, y)) hC edge hM (farey_smul (H.le hκ) hM)
    have b := flow_add (E := (x, y)) hC edge (farey_smul (E := (x, y)) (H.le hκ) edge) (farey_smul (H.le hκ) hM)
    rw [invariant hκ] at b
    omega
  -- On the way around `p` we cross at most one edge from each orbit of edges at `p`.
  have turn {p u} (hu : Farey p u) : ∃ z, Farey p z ∧ Ccw p u z ∧ generator Q K p p = p ∧ generator Q K p u = z ∧
      ∀ κ ∈ K, κ p = p → Ccw p u (κ u) → ¬ Ccw p z (κ u) → κ u = z := by
    obtain ⟨n, pos, eq, mem⟩ := H.generator_eq p
    have fixed : generator Q K p p = p := eq ▸ Q.zpow_loop_apply_self p n
    refine ⟨_, by simpa only [fixed] using hu.map (deck_le_modular (H.le (H.generator_mem p))),
      eq ▸ (Q.ccw_zpow_loop_iff (i := 0) hu.ne.symm).2 pos, fixed, rfl, fun κ hκ fixed after before => ?_⟩
    obtain ⟨k, rfl⟩ := exists_eq_zpow_loop (H.le hκ) fixed
    rw [eq, ccw_zpow_loop_iff hu.ne.symm, not_lt] at before
    rw [eq, before.antisymm (Int.le_of_dvd ((Q.ccw_zpow_loop_iff (i := 0) hu.ne.symm).1 after) ((mem k).1 hκ))]
  have last {p u z : Cusp} (ccw : Ccw p u z) : side (p, z) (p, z) = 1 ∧ side (p, u) (p, z) = 0 :=
    ⟨ite_eq_left (.inr ⟨rfl, rfl⟩), ite_eq_right (by simp only [OnLeft, Reaches, true_and]; by_picture [ccw])⟩
  refine ⟨fun κ => flow C (x, y) (κ • (x, y)), fun κ hκ δ hδ => ?_, ?_, ?_, fun p hx hy => ?_⟩ <;> dsimp only
  · rw [← invariant hκ _ (δ • _), ← mul_smul,
      flow_add (E := (x, y)) hC edge (hC _ ⟨κ, hκ, rfl⟩) (hC _ ⟨_, mul_mem hκ hδ, rfl⟩)]
  · obtain ⟨z, hz, ccw, fixed, moves, only⟩ := turn edge
    rw [smul_chord, fixed, moves, flow, finsum_eq_single _ (x, z),
      ite_eq_left ⟨_, H.generator_mem x, Prod.ext fixed moves⟩, (last ccw).1, (last ccw).2, sub_zero]
    refine fun G ne => ite_eq_right_iff.2 fun mem => sub_eq_zero.2 (of_not_not fun crossed => ne ?_)
    have := side_turn edge hz ccw (hC G mem) crossed
    obtain ⟨κ, hκ, rfl⟩ := mem
    obtain ⟨a, b, c⟩ := this.resolve_right fun a => apart (mem_orbit_symm.1 ⟨⟨κ, hκ⟩, a.1⟩)
    exact Prod.ext a (only κ hκ a b c)
  · obtain ⟨z, hz, ccw, fixed, moves, only⟩ := turn edge.symm
    rw [anywhere (H.generator_mem y) (M := (y, x)) edge.symm, smul_chord, fixed, moves, flow,
      finsum_eq_single _ (y, z).swap, ite_eq_left ⟨_, H.generator_mem y, Prod.ext moves fixed⟩,
      side_swap (M := (y, z)) (E := (y, z)) hz hz, side_swap (M := (y, x)) (E := (y, z)) edge.symm hz, (last ccw).1,
      (last ccw).2]
    · rfl
    refine fun G ne => ite_eq_right_iff.2 fun mem => sub_eq_zero.2 (of_not_not fun crossed => ne ?_)
    have := side_turn edge.symm hz ccw (hC G mem) crossed
    obtain ⟨κ, hκ, rfl⟩ := mem
    obtain ⟨a, b, c⟩ := this.resolve_left fun a => apart ⟨⟨κ, hκ⟩, a.1⟩
    exact Prod.ext (only κ hκ a b c) a
  · obtain ⟨u, hu⟩ := exists_farey p
    obtain ⟨z, hz, ccw, fixed, moves, -⟩ := turn hu
    rw [anywhere (H.generator_mem p) (M := (p, u)) hu, smul_chord, fixed, moves]
    refine finsum_eq_zero_of_forall_eq_zero fun G => ite_eq_right_iff.2 fun mem =>
      sub_eq_zero.2 (of_not_not fun crossed => ?_)
    have := side_turn hu hz ccw (hC G mem) crossed
    obtain ⟨κ, hκ, rfl⟩ := mem
    exact this.elim (fun a => hx ⟨⟨κ, hκ⟩, a.1⟩) fun a => hy ⟨⟨κ, hκ⟩, a.1⟩

open Classical in
/-- Among the loops around the cusps in `V`, some character sees only those in the orbit of `x`. It counts crossings
with the orbit of a path from `x` to a far cusp. -/
theorem exists_character (x : Cusp) (V : Finset Cusp) :
    ∃ χ : Perm Cusp → ℤ, IsCharacter K χ ∧ ∀ p ∈ V, χ (generator Q K p) = if p ∈ orbit K x then 1 else 0 := by
  have path (y) : ∃ χ : Perm Cusp → ℤ, IsCharacter K χ ∧
      ∀ p, χ (generator Q K p) = (if p ∈ orbit K x then 1 else 0) - if p ∈ orbit K y then 1 else 0 := by
    induction farey_connected x y with
    | refl => exact ⟨fun _ => 0, fun _ _ _ _ => rfl, fun _ => (sub_self _).symm⟩
    | @tail y z _ edge ih =>
      by_cases same : z ∈ orbit K y
      · rwa [orbit_eq_iff.2 same]
      obtain ⟨χ, hχ, values⟩ := ih
      obtain ⟨η, hη, tail, head, rest⟩ := H.exists_character_edge edge same
      refine ⟨fun κ => χ κ + η κ, fun κ hκ δ hδ => by simp only [hχ κ hκ δ hδ, hη κ hκ δ hδ]; omega, fun p => ?_⟩
      by_cases hy : p ∈ orbit K y <;> by_cases hz : p ∈ orbit K z
      · exact absurd (orbit_eq_iff.2 hy ▸ mem_orbit_symm.1 hz) same
      · simp [values, hy, hz, H.apply_generator_eq hη hy, tail]
      · simp [values, hy, hz, H.apply_generator_eq hη hz, head, sub_eq_add_neg]
      · simp [values, hy, hz, rest p hy hz]
  obtain ⟨y, far⟩ := H.far V
  exact (path y).imp fun χ a => ⟨a.1, fun p hp => by rw [a.2, ite_eq_right (far p hp), sub_zero]⟩

/-- A character modulo `n` that vanishes on the loops has a lift that vanishes on any finitely many of them. -/
theorem exists_lift {n : ℕ} {ρ : Perm Cusp → ZMod n} (hρ : IsCharacter K ρ) (vanishes : ∀ p, ρ (generator Q K p) = 0)
    (V : Finset Cusp) :
    ∃ χ : Perm Cusp → ℤ, IsCharacter K χ ∧ (∀ κ ∈ K, (χ κ : ZMod n) = ρ κ) ∧ ∀ p ∈ V, χ (generator Q K p) = 0 := by
  classical
  induction V using Finset.induction_on with
  | empty => simpa using hρ.exists_lift H.le
  | insert x V _ ih =>
    obtain ⟨χ, hχ, lifts, zero⟩ := ih
    obtain ⟨η, hη, values⟩ := H.exists_character x (insert x V)
    refine ⟨fun κ => χ κ - χ (generator Q K x) * η κ, fun κ hκ δ hδ => by simp only [hχ κ hκ δ hδ, hη κ hκ δ hδ]; ring,
      fun κ hκ => by simp [lifts κ hκ, lifts _ (H.generator_mem x), vanishes], fun p hp => ?_⟩
    by_cases same : p ∈ orbit K x
    · simp [values p hp, same, H.apply_generator_eq hχ same]
    · simp [values p hp, same, zero p ((Finset.mem_insert.1 hp).resolve_left fun eq => same (eq ▸ mem_orbit_self p))]

end IsInfiniteCover

end MappingClasses.Branched
