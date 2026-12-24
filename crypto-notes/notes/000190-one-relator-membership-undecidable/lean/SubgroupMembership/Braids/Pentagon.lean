import SubgroupMembership.Braids.ArtinAction
import SubgroupMembership.Braids.Centre
import SubgroupMembership.Braids.PingPong
import SubgroupMembership.Braids.Relations

/-!
# The pentagon's group inside the braid groups (Section 6.3)

The paper quotes Koberda's theorem to see that high powers of the five twists satisfy no relations but those of the
pentagon. Here this case is proved directly, for all exponents from 3 on. The twists play ping-pong with paths, and the
mark that a twist leaves on a path is that the path winds around its curve.
-/

namespace SubgroupMembership.Pentagon

open Function Twist
open SimpleGraph (cycleGraph)

/-! ## Neighbouring twists commute -/

theorem commute_twist_succ (i : Fin 5) : Commute (twist i) (twist (i + 1)) :=
  have left := commute_fullTwist (BraidGroup.braid (n := 4) (i := (0 : Fin 3)) (j := (1 : Fin 3)) rfl)
  have right := commute_fullTwist (BraidGroup.braid (n := 4) (i := (1 : Fin 3)) (j := (2 : Fin 3)) rfl)
  match i with
  | 0 => Commute.pow_pow (BraidGroup.commute (n := 4) (i := (0 : Fin 3)) (j := (2 : Fin 3)) (by decide)) 2 2
  | 1 => right.2.symm.pow_left 2
  | 2 => right.1.pow_right 2
  | 3 => left.2.symm.pow_left 2
  | 4 => left.1.pow_right 2

/-- Sends the generators of `A(C₅)` to the `k`-th powers of the five twists. -/
def toBraids (k : ℕ) : ArtinGroup (cycleGraph 5) →* BraidGroup 4 :=
  ArtinGroup.lift (fun i => twist i ^ k) fun i j adj => by
    obtain rfl | rfl : j = i + 1 ∨ i = j + 1 := by revert i j; decide
    exacts [(commute_twist_succ i).pow_pow k k, (commute_twist_succ j).symm.pow_pow k k]

@[simp] theorem toBraids_a (k : ℕ) (i : Fin 5) : toBraids k (a i) = twist i ^ k := ArtinGroup.lift_of ..

/-! ## The five curves -/

/-- The left (`false`) and right (`true`) arc that each curve of Figure 6 crosses. -/
def arc (i : Fin 5) (side : Bool) : ℕ := cond side (![2, 4, 4, 3, 3] i) (![0, 2, 1, 1, 0] i)

/-- The arcs that a curve encloses. -/
abbrev inside (i : Fin 5) : Set ℕ := Set.Ioo (arc i false) (arc i true)

theorem isTwist_twist (i : Fin 5) : IsTwist (artinAction 4 (twist i)) (arc i false) (arc i true) (inside i) 1 :=
  have two (j : Fin (4 - 1)) : IsTwist (artinAction 4 (.σ j ^ 2)) j.val (j + 2) (Set.Ioo j.val (j + 2)) 1 := by
    rw [map_pow, artinAction_σ]
    exact isTwist_two_strands j
  have three (j j' : Fin (4 - 1)) (h : j'.val = j + 1) :
      IsTwist (artinAction 4 ((.σ j * .σ j') ^ 3)) j.val (j + 3) (Set.Ioo j.val (j + 3)) 1 := by
    rw [map_pow, map_mul, artinAction_σ, artinAction_σ, h]
    exact isTwist_three_strands j
  match i with
  | 0 => two (0 : Fin 3)
  | 1 => two (2 : Fin 3)
  | 2 => three (1 : Fin 3) (2 : Fin 3) rfl
  | 3 => two (1 : Fin 3)
  | 4 => three (0 : Fin 3) (1 : Fin 3) rfl

/-- Curves that are not neighbours cross: one arc of the second lies inside the first, and the other outside. -/
theorem curves_cross : ∀ i j, i ≠ j → ¬(cycleGraph 5).Adj i j → ∃ b, (arc i false < arc j b ∧ arc j b < arc i true) ∧
    (arc j (!b) < arc i false ∨ arc i true < arc j (!b)) := by decide

/-- Neighbouring curves have exactly one arc in common. -/
theorem curves_touch : ∀ i j, (cycleGraph 5).Adj i j → ∃ b, (arc j b = arc i false ∨ arc j b = arc i true) ∧
    arc j (!b) ≠ arc i false ∧ arc j (!b) ≠ arc i true := by decide

/-! ## Ping-pong -/

/-- The paths that wind `m` times around the curve `i`. -/
def winding (m : ℕ) (i : Fin 5) : Set (FreeGroup ℕ) := {g | Winds (arc i false) (arc i true) m g}

theorem winds_of_mem {m : ℕ} {i : Fin 5} {g : FreeGroup ℕ} (h : g ∈ winding m i) :
    ∀ b, Winds (arc i b) (arc i (!b)) m g
  | false => h
  | true => winds_comm.1 h

/-- A path that enters all five curves, from the arc 5 outside them, and winds around none. -/
def probe : FreeGroup ℕ := .mk [(5, false), (1, true), (5, false), (2, true), (5, false), (3, true)]

theorem probe_enters : ∀ i, arc i true < 5 ∧
    ∃ r < arc i true, arc i false < r ∧ [(5, false), (r, true)] <:+: probe.toWord := by decide

theorem probe_not_winds : ∀ i, ¬Winds (arc i false) (arc i true) 2 probe := by unfold Winds; decide

/-- The strong mark of a twist is three turns around its curve, and the weak mark is two. -/
theorem isPingPong {k : ℕ} (hk : 3 ≤ k) :
    ArtinGroup.IsPingPong ((artinAction 4).comp (toBraids k)) probe (winding 3) (winding 2) := by
  have twists (i : Fin 5) (n : ℤ) :
      IsTwist ((artinAction 4).comp (toBraids k) (a i) ^ n) (arc i false) (arc i true) (inside i) (k * n) := by
    rw [MonoidHom.comp_apply, toBraids_a, map_pow, ← zpow_natCast, ← zpow_mul]
    exact (isTwist_twist i).zpow _
  have many {n : ℤ} (hn : n ≠ 0) : 3 ≤ (k * n).natAbs :=
    Int.natAbs_mul k n ▸ hk.trans (Nat.le_mul_of_pos_right k (Int.natAbs_pos.2 hn))
  refine ⟨probe_not_winds, fun _ _ h => Winds.mono h (by decide), fun i n hn => ?start,
    fun i j ne far n hn g h => ?crossing, fun i j adj n g h => ?commuting⟩
  case start =>
    obtain ⟨_, r, right, left, enters⟩ := probe_enters i
    exact ((twists i n).winds_of_enters ⟨left, right⟩ (by rw [Set.mem_Ioo]; omega) (by omega) (by omega)
      enters).mono (many hn)
  case crossing =>
    obtain ⟨b, within, outside⟩ := curves_cross i j ne far
    exact ((twists i n).winds_of_crossing within (by rw [Set.mem_Ioo]; omega) (by omega) (by omega)
      (winds_of_mem h b)).mono (many hn)
  case commuting =>
    obtain ⟨b, common, left, right⟩ := curves_touch i j adj
    suffices Winds (arc j b) (arc j (!b)) 2 (((artinAction 4).comp (toBraids k) (a i) ^ n) g) by
      cases b
      exacts [this, winds_comm.1 this]
    have winds := winds_of_mem h b
    rcases common with eq | eq <;> rw [eq] at winds ⊢
    exacts [(twists i n).winds_of_disjoint left right winds, (twists i n).swap.winds_of_disjoint right left winds]

/-! ## The embeddings -/

/-- The five powers generate a copy of `A(C₅)` in every braid group with at least four strands. -/
theorem addStrands_toBraids_injective {k n : ℕ} (hk : 3 ≤ k) (hn : 4 ≤ n) :
    Injective ((addStrands hn).comp (toBraids k)) := by
  have same : (artinAction n).comp (addStrands hn) = artinAction 4 := PresentedGroup.ext fun i => by
    rw [MonoidHom.comp_apply, addStrands_σ, artinAction_σ, artinAction_σ]
  have faithful := (isPingPong hk).injective (by unfold SimpleGraph.CliqueFree; decide)
  rw [← same] at faithful
  exact Injective.of_comp (f := artinAction n) faithful

theorem toBraids_injective {k : ℕ} (hk : 3 ≤ k) : Injective (toBraids k) :=
  Injective.of_comp (f := addStrands le_rfl) (addStrands_toBraids_injective hk le_rfl)

theorem center_eq_bot : Subgroup.center (ArtinGroup (cycleGraph 5)) = ⊥ := ArtinGroup.center_eq_bot (by decide)

/-- The copy has no centre, so it passes intact through every homomorphism that kills only central braids. -/
theorem comp_toBraids_injective {k : ℕ} (hk : 3 ≤ k) {G : Type} [Group G] {f : BraidGroup 4 →* G}
    (central : f.ker ≤ Subgroup.center _) : Injective (f.comp (toBraids k)) :=
  (injective_iff_map_eq_one _).2 fun g hg => Subgroup.mem_bot.1 <| center_eq_bot ▸ Subgroup.mem_center_iff.2 fun h =>
    toBraids_injective hk (by simpa only [map_mul] using Subgroup.mem_center_iff.1 (@central (toBraids k g) hg) _)

end SubgroupMembership.Pentagon
