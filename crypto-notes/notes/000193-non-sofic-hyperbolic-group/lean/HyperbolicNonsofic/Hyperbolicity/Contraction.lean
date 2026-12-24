import HyperbolicNonsofic.Hyperbolicity.GuessingGeodesics

/-!
# Graphs whose spheres contract towards the centre

In the hyperbolic plane, moving a fixed distance towards the centre halves the lengths of arcs of circles. A graph with
this property is hyperbolic. To guess a geodesic from `x` to `y`, follow both towards the centre until they are side by
side, and cross over there.
-/

namespace HyperbolicNonsofic

open Relation

variable {V : Type} {G : SimpleGraph V} {o : V}

/-- A choice of a parent for each vertex, one step closer to `o`. Passing to parents keeps neighbours side by side, and
doing so `C` times shrinks a path of two edges on a sphere around `o` to at most one edge. -/
structure SphereContraction (G : SimpleGraph V) (o : V) where
  parent : V → V
  C : ℕ
  connected : G.Connected
  step : ∀ v, G.dist v (parent v) ≤ 1
  descend : ∀ v, G.dist o (parent v) = G.dist o v - 1
  lower : ∀ u v, G.Adj u v → G.dist o u < G.dist o v → G.dist u (parent v) ≤ 1
  nonexpanding : ∀ u v, G.Adj u v → G.dist o u = G.dist o v → G.dist (parent u) (parent v) ≤ 1
  contract : ∀ x y z, G.Adj x y → G.Adj y z → G.dist o x = G.dist o y → G.dist o z = G.dist o y →
    G.dist (parent^[C] x) (parent^[C] z) ≤ 1

namespace SphereContraction

variable (P : SphereContraction G o) {x y z : V} {m n k : ℕ}

/-- The ancestor of `x` at distance `n` from `o`, or `x` itself if it is closer than that. -/
noncomputable def ancestor (n : ℕ) (x : V) : V := P.parent^[G.dist o x - n] x

theorem ancestor_eq_self (h : G.dist o x ≤ n) : P.ancestor n x = x := by simp [ancestor, Nat.sub_eq_zero_of_le h]

theorem iterate_ancestor (h : n + k ≤ G.dist o x) : P.parent^[k] (P.ancestor (n + k) x) = P.ancestor n x := by
  rw [ancestor, ancestor, ← Function.iterate_add_apply]
  congr 1
  omega

theorem dist_root_ancestor (h : n ≤ G.dist o x) : G.dist o (P.ancestor n x) = n := by
  have descend (k) : G.dist o (P.parent^[k] x) = G.dist o x - k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', P.descend, ih, Nat.sub_sub]
  rw [ancestor, descend]
  omega

theorem dist_ancestor_add (n k : ℕ) (x : V) : G.dist (P.ancestor n x) (P.ancestor (n + k) x) ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine P.connected.dist_triangle.trans (add_le_add ih ?_)
    obtain h | h := le_or_gt (G.dist o x) (n + k)
    · simp [P.ancestor_eq_self h, P.ancestor_eq_self (n := n + (k + 1)) (Nat.le_succ_of_le h)]
    · rw [← P.iterate_ancestor (k := 1) h, G.dist_comm]
      exact P.step _

/-- Both `x` and `y` have an ancestor at distance `n` from `o`, and the two are equal or adjacent. -/
def Together (n : ℕ) (x y : V) : Prop :=
  n ≤ G.dist o x ∧ n ≤ G.dist o y ∧ G.dist (P.ancestor n x) (P.ancestor n y) ≤ 1

variable {P}

theorem Together.symm (h : P.Together n x y) : P.Together n y x := ⟨h.2.1, h.1, G.dist_comm ▸ h.2.2⟩

theorem together_zero : P.Together 0 x y := by
  have root (v) : P.ancestor 0 v = o :=
    (P.connected.dist_eq_zero_iff.1 (P.dist_root_ancestor (Nat.zero_le _))).symm
  simp [Together, root]

theorem Together.mono (h : P.Together n x y) (le : m ≤ n) : P.Together m x y := by
  induction n, le using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    obtain ⟨hx, hy, close⟩ := h
    refine ih ⟨by omega, by omega, ?_⟩
    rw [← P.iterate_ancestor hx, ← P.iterate_ancestor hy]
    obtain e | adj := (graph_dist_le_one_iff P.connected).1 close
    · simp [e]
    · exact P.nonexpanding _ _ adj (by rw [P.dist_root_ancestor hx, P.dist_root_ancestor hy])

theorem together_of_close (close : G.dist x y ≤ 1) (le : G.dist o x ≤ G.dist o y) : P.Together (G.dist o x) x y := by
  refine ⟨le_rfl, le, ?_⟩
  rw [P.ancestor_eq_self le_rfl]
  obtain e | lt := le.eq_or_lt
  · rwa [P.ancestor_eq_self e.ge]
  have := P.connected.dist_triangle (u := o) (v := x) (w := y)
  rw [← P.iterate_ancestor (k := 1) lt, P.ancestor_eq_self (by omega)]
  exact P.lower x y (((graph_dist_le_one_iff P.connected).1 close).resolve_left fun e => lt.ne (e ▸ rfl)) lt

/-- Being together is transitive, at the price of `C` steps towards `o`. In a tree there would be no price. -/
theorem Together.trans (h : P.Together (n + P.C) x y) (h' : P.Together (n + P.C) y z) : P.Together n x z := by
  obtain ⟨hx, hy, xy⟩ := h
  obtain ⟨-, hz, yz⟩ := h'
  obtain e | adj := (graph_dist_le_one_iff P.connected).1 xy
  · exact .mono ⟨hx, hz, e ▸ yz⟩ (n.le_add_right _)
  obtain e | adj' := (graph_dist_le_one_iff P.connected).1 yz
  · exact .mono ⟨hx, hz, e ▸ xy⟩ (n.le_add_right _)
  refine ⟨by omega, by omega, ?_⟩
  rw [← P.iterate_ancestor hx, ← P.iterate_ancestor hz]
  apply P.contract _ _ _ adj adj' <;> simp only [P.dist_root_ancestor, hx, hy, hz]

variable (P)

/-- The guess for a geodesic from `x` to `y`: their ancestors, down to the first two that are together. -/
def route (x y : V) : Set V := {v | ∃ k, ¬ P.Together (k + 1) x y ∧ (v = P.ancestor k x ∨ v = P.ancestor k y)}

theorem route_symm : P.route x y ⊆ P.route y x := fun _ ⟨k, apart, h⟩ => ⟨k, mt .symm apart, h.symm⟩

theorem route_joins {h : ℕ} (one_le : 1 ≤ h) : ReflTransGen (fun a b => b ∈ P.route x y ∧ G.dist a b ≤ h) x y := by
  obtain ⟨m, together, apart⟩ : ∃ m, P.Together m x y ∧ ¬ P.Together (m + 1) x y := by
    by_contra! next
    have : P.Together (G.dist o x + 1) x y := Nat.rec (motive := (P.Together · x y)) together_zero next _
    exact Nat.not_succ_le_self _ this.1
  have above (k) : ¬ P.Together (m + k + 1) x y := fun h => apart (h.mono (by omega))
  have joins (k) : ReflTransGen (fun a b => b ∈ P.route x y ∧ G.dist a b ≤ h)
      (P.ancestor (m + k) x) (P.ancestor (m + k) y) := by
    induction k with
    | zero => exact .single ⟨⟨m, apart, .inr rfl⟩, together.2.2.trans one_le⟩
    | succ k ih =>
      have step (v) := (P.dist_ancestor_add (m + k) 1 v).trans one_le
      exact (ih.head ⟨⟨_, above k, .inl rfl⟩, G.dist_comm ▸ step x⟩).tail ⟨⟨_, above (k + 1), .inr rfl⟩, step y⟩
  have := joins (G.dist o x + G.dist o y)
  rwa [P.ancestor_eq_self (by omega), P.ancestor_eq_self (by omega)] at this

theorem route_small (close : G.dist x y ≤ 1) : ∀ v ∈ P.route x y, G.dist v x ≤ 2 := by
  rintro v ⟨k, apart, hv⟩
  have := triangle_inequalities P.connected o x y
  have high : G.dist o x ≤ k ∨ G.dist o y ≤ k := by
    by_contra! low
    obtain le | le := le_total (G.dist o x) (G.dist o y)
    · exact apart ((together_of_close close le).mono low.1)
    · exact apart ((together_of_close (by omega) le).mono low.2).symm
  have near_x := P.dist_ancestor_add k 1 x
  have near_y := P.dist_ancestor_add k 1 y
  rw [P.ancestor_eq_self (n := k + 1) (by omega)] at near_x near_y
  have := P.connected.dist_triangle (u := v) (v := y) (w := x)
  obtain rfl | rfl := hv <;> omega

/-- If the ancestors of `x` and `y` have parted, then `C` steps further out those of `z` have parted from one or the
other. -/
theorem route_slim : Slim G P.route (P.C + 2) := by
  have side {x y k} (z) (apart : ¬ P.Together (k + 1) x y) :
      ∃ w ∈ P.route x z ∪ P.route z y, G.dist (P.ancestor k x) w ≤ P.C + 2 := by
    by_cases xz : P.Together (k + P.C + 1) x z
    · have zy : ¬ P.Together (k + P.C + 1) z y := fun zy => apart (.trans (xz.mono (by omega)) (zy.mono (by omega)))
      have across := (xz.mono (m := k) (by omega)).2.2
      exact ⟨_, .inr ⟨_, zy, .inl rfl⟩,
        (P.connected.dist_triangle.trans (add_le_add across (P.dist_ancestor_add k P.C z))).trans (by omega)⟩
    · exact ⟨_, .inl ⟨_, xz, .inl rfl⟩, (P.dist_ancestor_add k P.C x).trans (by omega)⟩
  rintro x y z _ ⟨k, apart, rfl | rfl⟩
  · exact side z apart
  · obtain ⟨w, hw, near⟩ := side z (mt .symm apart)
    exact ⟨w, hw.symm.imp (P.route_symm ·) (P.route_symm ·), near⟩

theorem isGuess_route : IsGuess G P.route (P.C + 2) where
  start_mem x _ := ⟨G.dist o x, fun h => Nat.not_succ_le_self _ h.1, .inl (P.ancestor_eq_self le_rfl).symm⟩
  joins _ _ := P.route_joins (by omega)
  small _ _ close v hv := (P.route_small close v hv).trans (by omega)
  slim := P.route_slim

end SphereContraction

end HyperbolicNonsofic
