import OneWayActions.Actions.Encoded
import OneWayActions.OneOracle.Distinguishing
import OneWayActions.Background.Symmetry

/-!
# The action is pseudorandom

This is the game for `W₁` at the end of Section 6.2, and for `Wₜ` in Section 7.2. If the orbits merge in the quotient, then a
point and its image are as good as independent there.
-/

noncomputable section
namespace OneWayActions
open Complexity Cryptography Classical Filter Shared

namespace Blueprint
variable {M G Ω Y : Type} [Group M] [Group G] [Finite G] [MulAction M Ω] (B : Blueprint M G Ω) (t : ℕ)

/-- The law of `t` independent points and their images under one secret. -/
def related : Law ((Fin t → B.Point) × (Fin t → B.Point)) :=
  (B.points.iid (Fin t)).bind fun x => law fun g => (x, fun i => B.act g (x i))

/-- The law of twice `t` independent points. -/
def unrelated : Law ((Fin t → B.Point) × (Fin t → B.Point)) := (B.points.iid (Fin t)).prod (B.points.iid (Fin t))

/-- The probability that two independent `t`-tuples of positions lie in different orbits even after hashing. -/
def chanceApart (hash : Ω → Y) : ℝ :=
  ((B.start.iid (Fin t)).prod (B.start.iid (Fin t))).pr fun z => ¬∃ m : M, ∀ i, hash (m • z.1 i) = hash (z.2 i)

variable {t}

/-- A tuple of points, with hashes in place of the positions. -/
def hashed (hash : Ω → Y) (x : Fin t → B.Point) (i : Fin t) : Y × B.Coset := (x i).map hash id

variable (few : t ≤ 1 ∨ Function.Surjective B.embed) (hash : Ω → Y)
include few

omit [Finite G] in
/-- If there is only one point, or only one coset, then all the points have the same coset. -/
theorem exists_common_coset (x : Fin t → B.Point) : ∃ b, ∀ i, (x i).2 = b := by
  rcases few with one | onto
  · rcases t.eq_zero_or_pos with rfl | pos
    · exact ⟨default, fun i => i.elim0⟩
    · exact ⟨(x ⟨0, pos⟩).2, fun i => congrArg (fun i => (x i).2) (Fin.ext (show i.val = 0 by omega))⟩
  · exact ⟨QuotientGroup.mk 1, fun i => (QuotientGroup.out_eq' _).symm.trans (QuotientGroup.eq.2 (onto _))⟩

/-- Then one element can move all the cosets. So if the orbits of tuples of positions merge, so do those of points. -/
theorem pr_apart_le : ((B.unrelated t).pr fun x =>
    ¬∃ g, (B.hashed hash fun i => B.act g (x.1 i)) = B.hashed hash x.2) ≤ B.chanceApart t hash := by
  rw [chanceApart, unrelated, ← Law.prod_map_fst B.start (unif B.Coset)]
  simp only [Law.iid, Law.pi_map, Law.map_prod_map, Law.pr_map]
  refine Law.pr_mono _ fun x => mt fun ⟨m, same⟩ => ?_
  obtain ⟨b, first⟩ := B.exists_common_coset few x.1
  obtain ⟨b', second⟩ := B.exists_common_coset few x.2
  exact ⟨B.lift m b b', funext fun i => by rw [hashed, ← first i, act_lift]; exact Prod.ext (same i) (second i).symm⟩

/-- So after hashing, related points are close to unrelated ones. -/
theorem close_related_unrelated (invariant : ∀ (m : M) z z', hash z = hash z' → hash (m • z) = hash (m • z')) :
    Close (B.chanceApart t hash) ((B.related t).map fun x => (B.hashed hash x.1, B.hashed hash x.2))
      ((B.unrelated t).map fun x => (B.hashed hash x.1, B.hashed hash x.2)) := by
  have keeps (g : G) : (B.points.iid (Fin t)).map (fun x i => B.act g (x i)) = B.points.iid (Fin t) :=
    (Law.pi_map (fun _ => B.points) fun _ => B.act g).symm.trans (congrArg (Law.iid · (Fin t)) (B.points_map_act g))
  have passes (g : G) (x x' : Fin t → B.Point) (same : B.hashed hash x = B.hashed hash x') :
      (B.hashed hash fun i => B.act g (x i)) = B.hashed hash fun i => B.act g (x' i) := by
    funext i
    obtain ⟨position, coset : (x i).2 = (x' i).2⟩ := Prod.ext_iff.1 (congrFun same i)
    simp only [act, Prod.map, hashed, coset, invariant _ _ _ position]
  have composes (g h : G) (x : Fin t → B.Point) : (fun i => B.act (g * h) (x i)) = fun i => B.act g (B.act h (x i)) :=
    funext fun i => B.act_mul g h (x i)
  have close := close_of_one_orbit (fun (g : G) (x : Fin t → B.Point) i => B.act g (x i)) composes _ keeps _ passes
  exact close.mono (B.pr_apart_le few hash)

end Blueprint

namespace Blueprints
variable {Ω M G : ℕ → Type} [∀ n, Finite (Ω n)] {T : Towers Ω} [∀ n, Group (M n)] [∀ n, MulAction (M n) (Ω n)]
  [∀ n, Group (G n)] [∀ n, Coded (G n)] [∀ n, Bits (G n)] [∀ n, Finite (G n)] (B : Blueprints T M G) {S : ℕ → ℝ}

/-- The player is shown two tuples of points, as `t` pairs of strings. -/
def asPairs (n t : ℕ) : Presentation ((Fin t → (B.nth n).Point) × (Fin t → (B.nth n).Point)) (Fin t ⊕ Fin t) (Ω n)
    (Str (T.length n)) (Fin t → Str (B.length n) × Str (B.length n)) where
  shown x k := (Sum.elim x.1 x.2 k).1
  input x y i := (B.join n (y (.inl i), (x.1 i).2), B.join n (y (.inr i), (x.2 i).2))

/-- Related points give the first law of Definition 4.1. -/
theorem seen_related (w : T.hashing.World) (n t : ℕ) : ((B.nth n).related t).map ((B.asPairs n t).seen (T.encode w n)) =
    (unif (G n)).bind fun g => ((B.action w n).points.map fun s => (s, (B.action w n).act g s)).iid (Fin t) :=
  calc _ = (unif (G n)).bind fun g => ((B.nth n).points.iid (Fin t)).map fun x i =>
          (B.write w n (x i), B.write w n ((B.nth n).act g (x i))) := Law.bind_comm _ _ _
    _ = _ := Law.bind_congr _ fun g => by
      simp only [← action_write]
      exact (Law.pi_map (fun _ => (B.nth n).points) fun _ x => (B.write w n x, (B.action w n).act g (B.write w n x))).symm

/-- Unrelated points give the second. -/
theorem seen_unrelated (w : T.hashing.World) (n t : ℕ) : ((B.nth n).unrelated t).map ((B.asPairs n t).seen (T.encode w n)) =
    ((B.action w n).points.prod (B.action w n).points).iid (Fin t) := by
  simp only [Law.iid, Law.pi_prod]
  simp only [Law.pi_map, Law.map_prod_map, Law.map_map]
  rfl

/-- **The action is pseudorandom on `t` samples,** if the orbits of `t`-tuples merge. The cosets move in public, so for more
than one sample we ask that there be only one coset. -/
theorem eventually_pseudorandomOn (resists : T.Resists S) {t : ℕ → ℕ} (poly : PolyBounded t)
    (few : ∀ n, t n ≤ 1 ∨ Function.Surjective (B.nth n).embed)
    (merges : ∀ᶠ n in atTop, (T.tower n).MergesOrbits (M n) (B.nth n).start (t n) (1 / (2 * S n))) :
    ∀ᶠ w in T.hashing.worlds, ∀ᶠ n in atTop, (B.action w n).PseudorandomOn w.oracle (S n) (t n) := by
  have short : PolyBounded fun n =>
      Fintype.card (Fin (t n) ⊕ Fin (t n)) + len (Fin (t n) → Str (B.length n) × Str (B.length n)) + 1 := by
    simp only [len_fun, len_prod, len_F2, Fintype.card_sum, Fintype.card_fin]
    fun_prop
  have alike : ∀ᶠ n in atTop, ∀ j ≤ (T.tower n).height, (B.asPairs n (t n)).LookAlike
      ((B.nth n).related (t n)) ((B.nth n).unrelated (t n)) ((T.tower n).level j) (1 / (2 * S n)) := by
    filter_upwards [merges] with n merges j le
    exact ⟨_, merges j le, fun ω encode => ((B.nth n).close_related_unrelated (few n) _ (B.invariant n j ω)).map
      fun x i => (B.join n (Prod.map encode id (x.1 i)), B.join n (Prod.map encode id (x.2 i)))⟩
  refine (resists.eventually_hardToDistinguish _ short alike).mono fun w hard => hard.mono fun n hard => ?_
  rwa [seen_related, seen_unrelated] at hard

/-- **The action is pseudorandom,** if the orbits merge. -/
theorem eventually_pseudorandom (resists : T.Resists S)
    (merges : ∀ᶠ n in atTop, (T.tower n).MergesOrbits (M n) (B.nth n).start 1 (1 / (2 * S n))) :
    ∀ᶠ w in T.hashing.worlds, ∀ᶠ n in atTop, (B.action w n).Pseudorandom w.oracle (S n) :=
  (B.eventually_pseudorandomOn resists (t := fun _ => 1) (by fun_prop) (fun _ => .inl le_rfl) merges).mono
    fun _ hard => hard.mono fun _ => Action.PseudorandomOn.pseudorandom

end Blueprints
end OneWayActions
