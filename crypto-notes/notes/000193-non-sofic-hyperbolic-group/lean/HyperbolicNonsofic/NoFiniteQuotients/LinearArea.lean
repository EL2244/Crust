import HyperbolicNonsofic.Definitions
import HyperbolicNonsofic.Hyperbolicity.Geodesics

/-!
# Loops in a hyperbolic graph enclose little area

Map a graph to the plane without stretching its edges. If the graph is hyperbolic, then the signed area that the image
of a loop encloses is at most proportional to the length of the loop. This is the linear isoperimetric inequality, in a
form that needs no van Kampen diagrams. `Divergence` proves the converse.

The plane is `ℝ × ℝ`, in which Mathlib's distance is the larger of the differences of the two coordinates.
-/

noncomputable section

namespace HyperbolicNonsofic

open SimpleGraph

variable {V : Type} {G : SimpleGraph V} {f : V → ℝ × ℝ} {x y z : V}

/-- Twice the signed area that the segment from `a` to `b` sweeps out, as seen from the origin. -/
def cross (a b : ℝ × ℝ) : ℝ := a.1 * b.2 - b.1 * a.2

@[simp] theorem cross_self (a : ℝ × ℝ) : cross a a = 0 := sub_self _

theorem cross_swap (a b : ℝ × ℝ) : cross b a = -cross a b := (neg_sub ..).symm

/-- Small triangles have small area. -/
theorem abs_cross_triangle (a b c : ℝ × ℝ) : |cross a b + cross b c - cross a c| ≤ 2 * dist a b * dist b c :=
  calc _ = |(a.1 - b.1) * (b.2 - c.2) - (a.2 - b.2) * (b.1 - c.1)| := by unfold cross; ring_nf
    _ ≤ |a.1 - b.1| * |b.2 - c.2| + |a.2 - b.2| * |b.1 - c.1| := by rw [← abs_mul, ← abs_mul]; exact abs_sub ..
    _ ≤ dist a b * dist b c + dist a b * dist b c := by gcongr <;> simp [Prod.dist_eq, Real.dist_eq]
    _ = _ := by ring

/-- For any map `f` to the plane that stretches no edge, the area that an edge sweeps out is the increment of a function
`P` on the vertices, up to an error whose bound does not depend on `f`. Around a loop the increments cancel, and only
the errors remain. -/
def HasLinearArea (G : SimpleGraph V) : Prop :=
  ∃ C : ℕ, ∀ f : V → ℝ × ℝ, (∀ x y, G.Adj x y → Dist.dist (f x) (f y) ≤ 1) →
    ∃ P : V → ℝ, ∀ x y, G.Adj x y → |P y - P x - cross (f x) (f y)| ≤ C

/-- Twice the area that the image of a walk sweeps out. -/
def swept (f : V → ℝ × ℝ) (p : G.Walk x y) : ℝ := (p.darts.map fun d => cross (f d.fst) (f d.snd)).sum

theorem swept_append (p : G.Walk x y) (q : G.Walk y z) : swept f (p.append q) = swept f p + swept f q := by
  simp [swept]

theorem swept_cons (h : G.Adj x y) (p : G.Walk y z) : swept f (.cons h p) = cross (f x) (f y) + swept f p := rfl

/-- In any graph, the area between a walk and its chord is at most quadratic. -/
theorem abs_swept_sub_le (short : ∀ x y, G.Adj x y → Dist.dist (f x) (f y) ≤ 1) (p : G.Walk x y) :
    Dist.dist (f x) (f y) ≤ p.length ∧ |swept f p - cross (f x) (f y)| ≤ p.length ^ 2 := by
  induction p with
  | nil => simp [swept]
  | @cons x y z adj p ih =>
    have triangle := abs_cross_triangle (f x) (f y) (f z)
    grw [short x y adj, ih.1] at triangle
    push_cast [swept_cons, Walk.length_cons, abs_le] at ih triangle ⊢
    exact ⟨by linarith [_root_.dist_triangle (f x) (f y) (f z), short x y adj], by linarith, by linarith⟩

/-- **Dehn's algorithm.** Every loop in a hyperbolic graph has a short piece that is not geodesic. Otherwise the
four-point condition would fail around the point of the loop that is farthest from its start. -/
theorem IsHyperbolic.exists_shortcut (hG : IsHyperbolic G) : ∃ K : ℕ, ∀ (c : ℕ → V) (n : ℕ), 0 < n → c n = c 0 →
    ∃ i m, i + m ≤ n ∧ m ≤ K ∧ G.dist (c i) (c (i + m)) ≠ m := by
  obtain ⟨δ, four⟩ := hG.four_point
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * δ + 1 := ⟨_, rfl⟩
  refine ⟨2 * m, fun c n pos closed => ?_⟩
  by_contra! h
  have straight (i j) (hij : i ≤ j ∧ j ≤ n ∧ j ≤ i + 2 * m) : G.dist (c i) (c j) = j - i := by
    simpa [hij.1] using h i (j - i) (by omega) (by omega)
  obtain ⟨t, ht, farthest⟩ := (Finset.Iic n).exists_max_image (G.dist (c 0) <| c ·) Finset.nonempty_Iic
  simp only [Finset.mem_Iic] at ht farthest
  have whole := straight 0 n
  have finish := straight t n
  rw [closed, G.dist_self] at whole
  rw [closed, G.dist_comm] at finish
  have := straight 0 t
  have := straight 0 (2 * m)
  have := farthest (2 * m)
  have inside : m ≤ t ∧ t + m ≤ n := by omega
  have := four (c 0) (c t) (c (t - m)) (c (t + m))
  rw [G.dist_comm (u := c t) (v := c (t - m)), straight (t - m) t (by omega), straight t (t + m) (by omega),
    straight (t - m) (t + m) (by omega)] at this
  have := farthest (t - m) (by omega)
  have := farthest (t + m) (by omega)
  omega

/-- **The linear isoperimetric inequality.** Each shortcut saves an edge, and changes the area by a bounded amount. -/
theorem IsHyperbolic.isoperimetric (hG : IsHyperbolic G) : ∃ C : ℕ, ∀ f : V → ℝ × ℝ,
    (∀ x y, G.Adj x y → Dist.dist (f x) (f y) ≤ 1) → ∀ {o} (p : G.Walk o o), 0 ≤ swept f p + C * p.length := by
  obtain ⟨K, shortcut⟩ := hG.exists_shortcut
  refine ⟨2 * K ^ 2, fun f short o p => ?_⟩
  induction hn : p.length using Nat.strong_induction_on generalizing p with | _ n ih
  subst hn
  obtain zero | pos := p.length.eq_zero_or_pos
  · cases p <;> simp [swept] at zero ⊢
  obtain ⟨u, v, a, b, c, rfl, small, ne⟩ : ∃ (u v : V) (a : G.Walk o u) (b : G.Walk u v) (c : G.Walk v o),
      a.append (b.append c) = p ∧ b.length ≤ K ∧ G.dist u v ≠ b.length := by
    obtain ⟨i, m, fits, small, ne⟩ := shortcut p.getVert _ pos (by simp)
    have length : ((p.drop i).take m).length = m := by simp; omega
    exact ⟨_, _, p.take i, (p.drop i).take m, (p.drop i).drop m, by simp only [Walk.append_take_drop_eq],
      by rwa [length], by rwa [length, Walk.drop_getVert]⟩
  obtain ⟨b', hb'⟩ := b.reachable.exists_walk_length_eq_dist
  have shorter : b'.length < b.length := hb' ▸ (dist_le b).lt_of_ne ne
  have rest := ih _ (by simpa) (a.append (b'.append c)) rfl
  have old := (abs_swept_sub_le short b).2
  have new := (abs_swept_sub_le short b').2
  grw [small] at old
  grw [shorter.le, small] at new
  have saved : (K : ℝ) ^ 2 * (b'.length + 1) ≤ K ^ 2 * b.length := by gcongr; exact_mod_cast shorter
  push_cast [swept_append, Walk.length_append, abs_le] at rest old new ⊢
  linarith

/-- **In a hyperbolic graph, areas are linear.** Let the cost of a walk be its area plus a multiple of its length, so
that no loop has negative cost. The function `P` is the least cost of a walk from a base point. -/
theorem IsHyperbolic.hasLinearArea (hG : IsHyperbolic G) : HasLinearArea G := by
  obtain ⟨C, loops⟩ := hG.isoperimetric
  obtain ⟨o⟩ := hG.connected.nonempty
  refine ⟨C, fun f short => ?_⟩
  let P (x : V) := ⨅ p : G.Walk o x, swept f p + C * p.length
  have step {x y} (adj : G.Adj x y) : P y - cross (f x) (f y) - C ≤ P x := by
    have : Nonempty (G.Walk o x) := hG.connected o x
    obtain ⟨back⟩ := hG.connected y o
    have bounded : BddBelow (Set.range fun p : G.Walk o y => swept f p + C * p.length) := by
      refine ⟨-swept f back - C * back.length, Set.forall_mem_range.2 fun p => ?_⟩
      have := loops f short (p.append back)
      push_cast [swept_append, Walk.length_append] at this
      linarith
    refine le_ciInf fun p => ?_
    have : P y ≤ swept f p + cross (f x) (f y) + C * (p.length + 1) :=
      (ciInf_le bounded (p.concat adj)).trans_eq (by simp [swept])
    linarith
  exact ⟨P, fun x y adj => abs_le.2 ⟨by linarith [step adj.symm, cross_swap (f x) (f y)], by linarith [step adj]⟩⟩

/-- The same property for a Cayley graph, in terms of the generators. -/
theorem hasLinearArea_mulCayley_iff {Γ : Type} [Group Γ] {S : Set Γ} : HasLinearArea (mulCayley S) ↔
    ∃ C : ℕ, ∀ f : Γ → ℝ × ℝ, (∀ g, ∀ s ∈ S, Dist.dist (f g) (f (g * s)) ≤ 1) →
      ∃ P : Γ → ℝ, ∀ g, ∀ s ∈ S, |P (g * s) - P g - cross (f g) (f (g * s))| ≤ C := by
  have edges {R : Γ → Γ → Prop} (refl : ∀ g, R g g) (symm : ∀ g h, R g h → R h g) :
      (∀ g h, (mulCayley S).Adj g h → R g h) ↔ ∀ g, ∀ s ∈ S, R g (g * s) := by
    simp only [mulCayley_adj']
    exact ⟨fun h g s hs => (eq_or_ne g (g * s)).elim (· ▸ refl g) fun ne => h _ _ ⟨ne, s, hs, .inl rfl⟩, by grind⟩
  exact exists_congr fun C => forall_congr' fun f => imp_congr (edges (by simp) (by simp [_root_.dist_comm]))
    (exists_congr fun P => edges (by simp) fun g h => by rw [cross_swap (f g) (f h)]; grind)

end HyperbolicNonsofic
