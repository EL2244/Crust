import MappingClasses.Arcs.Frames
import MappingClasses.Groups.Polygon
import MappingClasses.Groups.DehnNielsenBaer

/-!
# A surface of every genus with any number of punctures

We glue a polygon by the word `x₁ x₁⁻¹ ⋯ xₖ xₖ⁻¹ ∏ [aᵢ, bᵢ]`. Each *fold* `xⱼ xⱼ⁻¹` has a puncture of its own in the
middle. Then we change the triangulation, so that each of these `k` punctures lies inside a self-folded triangle, that
is, a triangle with two sides glued together. `Descent/Folding` needs this.
-/

noncomputable section

namespace MappingClasses

open Equiv Triangulation

/-- Just one edge begins at the puncture under `p`. -/
def Triangulation.HasValenceOne (Q : Triangulation) (p : Cusp) : Prop := ∃ y e, Q.Over p y e ∧ Q.next (Q.rev e) = e

namespace Orbifold

/-- Throw a lasso, an arc that encloses one puncture, from the cusp `y` around each of its neighbours in `P`. The lassos
cross neither each other nor the edges inside them, so all these are edges of another triangulation. -/
private theorem exists_valenceOne {Q : Triangulation} {P : Set Cusp} {y : Cusp} (edge : ∀ p ∈ P, Farey p y)
    (other : ∀ p ∈ P, Q.puncture p ≠ Q.puncture y) (distinct : P.InjOn Q.puncture) :
    ∃ Q' φ, IsLift Q Q' φ ∧ ∀ p ∈ P, Q'.HasValenceOne (φ p) := by
  have away {p γ} (hp : p ∈ P) (hγ : γ ∈ Q.deck) : γ p ≠ y := fun eq => other p hp (eq ▸ puncture_deck_apply hγ p).symm
  have lasso {p u v} (hp : p ∈ P) (apart : Q.Apart (u, v) (p, y)) (hv : Q.puncture v = Q.puncture y)
      (hu : ∀ γ ∈ Q.deck, γ p = u → u = p ∧ v = y) : Q.Apart (u, v) (y, Q.loop p y) := fun γ hγ => by
    show ¬ Linked u v (γ y) (γ (Q.loop p y))
    by_cases start : γ p = u
    · obtain ⟨rfl, rfl⟩ := hu γ hγ start
      obtain ⟨k, rfl⟩ := exists_eq_zpow_loop hγ start
      have less (i : ℤ) : Ccw u ((Q.loop u ^ i) v) v ↔ i < 0 := Q.ccw_zpow_loop_iff (j := 0) (edge u hp).ne.symm
      have more (i : ℤ) : Ccw u v ((Q.loop u ^ i) v) ↔ 0 < i := Q.ccw_zpow_loop_iff (i := 0) (edge u hp).ne.symm
      rw [← Perm.mul_apply, ← zpow_add_one]
      rintro (⟨before, after⟩ | ⟨before, after⟩) <;>
        have := (less _).1 before <;> have := (more _).1 after.rotate.rotate <;> omega
    have near : ¬ Linked u v (γ p) (γ y) := apart γ hγ
    have far : ¬ Linked u v (γ p) (γ (Q.loop p y)) := by simpa using apart _ (mul_mem hγ (Q.loop_mem p))
    have finish : γ p ≠ v := fun eq => other p hp (by rw [← hv, ← eq, puncture_deck_apply hγ])
    by_picture [near, far, start, finish]
  have rope {p q} (hp : p ∈ P) (hq : q ∈ P) : Q.Apart (q, y) (y, Q.loop p y) :=
    lasso hp (apart_of_farey (edge q hq) (edge p hp)) rfl fun γ hγ eq =>
      ⟨distinct hq hp (eq ▸ puncture_deck_apply hγ p), rfl⟩
  obtain ⟨Q', φ, hφ, edges⟩ := IsArcSystem.exists_frame (T := Q) (A := {a | ∃ p ∈ P, a = (p, y) ∨ a = (y, Q.loop p y)})
    ⟨by rintro _ ⟨p, hp, rfl | rfl⟩; exacts [(edge p hp).ne, (Q.ccw_loop (edge p hp).ne.symm).ne₂₃], by
      rintro _ ⟨p, hp, rfl | rfl⟩ _ ⟨q, hq, rfl | rfl⟩
      exacts [apart_of_farey (edge p hp) (edge q hq), rope hq hp, (rope hp hq).symm,
        lasso hq (rope hp hq).symm (puncture_deck_apply (Q.loop_mem p) y) fun _ hγ eq => (away hq hγ eq).elim]⟩
  refine ⟨Q', _, hφ.inv, fun p hp => ?_⟩
  have side : Farey (φ⁻¹ p) (φ⁻¹ y) := edges (a := (p, y)) ⟨p, hp, .inl rfl⟩
  have base : Farey (φ⁻¹ y) (φ⁻¹ (Q.loop p y)) := edges (a := (y, Q.loop p y)) ⟨p, hp, .inr rfl⟩
  have lies := Q'.over_under side
  have again := lies.map (Q'.loop_mem (φ⁻¹ p))
  rw [loop_apply_self] at again
  have triangle : FareyTriangle (φ⁻¹ p) (φ⁻¹ y) (Q'.loop (φ⁻¹ p) (φ⁻¹ y)) :=
    ⟨side, by rw [hφ.inv.loop_apply]; simpa using base, again.farey.symm, Q'.ccw_loop side.ne.symm⟩
  exact ⟨_, _, lies, (again.rev.next triangle.rotate.rotate).unique lies⟩

/-- In the polygon, the vertex inside a fold is a puncture of its own, and all other vertices are glued together. -/
private theorem exists_fan (g k : ℕ) (negative : 2 ≤ 2 * g + k) : ∃ F : Fan, F.n = 2 * k + 4 * g ∧ ∀ i < F.n,
    if i < 2 * k ∧ i % 2 = 1 then ∀ j < F.n, F.T.puncture (Fan.cusp i) = F.T.puncture (Fan.cusp j) → j = i
    else F.T.puncture (Fan.cusp i) = F.T.puncture (Fan.cusp 0) := by
  obtain ⟨partner, opp⟩ : ∃ partner : ℕ → ℕ, partner = fun i =>
    if i < 2 * k then if i % 2 = 0 then i + 1 else i - 1 else if (i - 2 * k) % 4 < 2 then i + 2 else i - 2 := ⟨_, rfl⟩
  replace opp := congrFun opp
  obtain ⟨F, size, rfl⟩ : ∃ F : Fan, F.n = 2 * k + 4 * g ∧ F.opp = partner := by
    refine ⟨⟨2 * k + 4 * g, partner, ?_, ?_, ?_, ?_⟩, rfl, rfl⟩
    all_goals grind
  have glued {i j : ℕ} (lt : j < F.n) (h : F.opp i + 1 = j) : F.glued i = j := by rw [Fan.glued, h, ite_eq_right lt.ne]
  refine ⟨F, size, fun i lt => ?_⟩
  split_ifs with fold
  · intro j hj same
    have lies {i} (lt : i < F.n) := F.vertex_side lt ▸ F.coe_sideEdge i ▸ F.lies_over (F.sideEdge i)
    obtain ⟨n, eq⟩ := (((lies lt).puncture_eq_iff (lies hj)).1 same).exists_nat_pow_eq
    refine (F.vertex_side hj).symm.trans ((congrArg (Fan.vertex ·.val) eq).symm.trans ?_)
    clear eq
    induction n with
    | zero => exact F.vertex_side lt
    | succ n ih =>
      rw [pow_succ']
      refine (F.vertex_next_rev (((F.T.next * F.T.rev) ^ n) (F.sideEdge i)).2).trans ?_
      simp only [ih, glued (i := i) lt (by rw [opp]; split_ifs <;> omega), ite_self]
  have step (i j : ℕ) (lt : i < F.n ∧ j < F.n) (h : F.opp i + 1 = j) :
      F.T.puncture (Fan.cusp j) = F.T.puncture (Fan.cusp i) :=
    puncture_eq_iff.2 ⟨_, F.petal_mem i, glued lt.2 h ▸ F.petal_cusp_glued lt.1⟩
  induction i using Nat.strong_induction_on with | _ i ih
  obtain rfl | h | h | h | h : i = 0 ∨ 0 < i ∧ i ≤ 2 * k ∨ 2 * k < i ∧ (i - 2 * k + 1) % 4 < 2 ∨ (i - 2 * k) % 4 = 1 ∨
    (i - 2 * k) % 4 = 2 := by omega
  · rfl
  on_goal 1 => rw [step (i - 2) i, ih]
  on_goal -3 => rw [step (i - 3) i, ih]
  on_goal -2 => rw [step (i + 1) i, step (i + 2) (i + 1), step (i - 1) (i + 2), ih]
  on_goal -1 => rw [← step i (i - 1), ih]
  all_goals first | omega | rw [opp]; split_ifs <;> omega

/-- There is a surface of genus `g` with the punctures `p 0, …, p k`, of which all but `p 0` have valence one. -/
theorem exists_folded_surface (g k : ℕ) (negative : 2 ≤ 2 * g + k) : ∃ (Q : Triangulation) (p : ℕ → Cusp),
    Q.size + 6 = 6 * (2 * g + k) ∧ (∀ x, ∃! i, i ≤ k ∧ Q.puncture (p i) = Q.puncture x) ∧
      ∀ i < k, Q.HasValenceOne (p (i + 1)) := by
  obtain ⟨F, size, vertices⟩ := exists_fan g k negative
  have alone {i j : ℕ} (hi : i ≤ k) (hj : j ≤ k) (pos : 0 < i)
      (same : F.T.puncture (Fan.cusp (2 * i - 1)) = F.T.puncture (Fan.cusp (2 * j - 1))) : i = j := by
    have only := vertices (2 * i - 1) (by omega)
    rw [ite_eq_left (by omega)] at only
    have := only _ (by omega) same
    omega
  obtain ⟨Q, φ, hφ, valence⟩ := exists_valenceOne (Q := F.T) (y := Fan.cusp 0)
    (P := {p | ∃ i < k, p = Fan.cusp (2 * (i + 1) - 1)})
    (by rintro _ ⟨i, -, rfl⟩; exact (Fan.triangle (2 * i)).farey.symm)
    (by rintro _ ⟨i, lt, rfl⟩ same; cases alone (i := i + 1) (j := 0) lt k.zero_le i.succ_pos same)
    (by rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ same; rw [alone (i := i + 1) (j := j + 1) hi hj i.succ_pos same])
  refine ⟨Q, fun i => φ (Fan.cusp (2 * i - 1)), ?_, φ.surjective.forall.2 fun x => ?_,
    fun i lt => valence _ ⟨i, lt, rfl⟩⟩
  · have : 3 * (F.n - 2) = Q.size := hφ.size_eq
    omega
  simp only [hφ.puncture_eq_iff]
  refine existsUnique_of_exists_of_unique ?_ fun i j ⟨hi, eq⟩ ⟨hj, eq'⟩ => ?_
  · obtain ⟨i, lt, γ, hγ, eq⟩ := F.exists_deck_cusp x
    rw [← puncture_deck_apply hγ x, eq]
    have vertex := vertices i lt
    split_ifs at vertex with fold
    exacts [⟨i / 2 + 1, by omega, by congr 2; omega⟩, ⟨0, k.zero_le, vertex.symm⟩]
  · have := fun pos => alone hi hj pos (eq.trans eq'.symm)
    have := fun pos => alone hj hi pos (eq'.trans eq.symm)
    omega

end Orbifold

end MappingClasses
