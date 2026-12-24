import HyperbolicNonsofic.Hyperbolicity.SlimTriangles
import HyperbolicNonsofic.NoFiniteQuotients.LinearArea

/-!
# A graph whose loops enclose little area is hyperbolic

A detour that leaves a geodesic to stay `r` away from one of its points encloses an area of about `r²`. If areas are
linear, such detours are therefore much longer than `r`. But a triangle that is `r`-slim and no slimmer gives one of
length at most `20 r`.
-/

namespace HyperbolicNonsofic

variable {V : Type} {G : SimpleGraph V} {p x y z : V} {c : ℕ → V} {r m n : ℕ} {A B B' : Set V}

/-! ## Detours -/

/-- One can walk from `x` to `y` in at most `n` steps, while staying at least `r` away from `p`. -/
def Detour (G : SimpleGraph V) (p : V) (r : ℕ) (x y : V) (n : ℕ) : Prop :=
  ∃ w : G.Walk x y, w.length ≤ n ∧ ∀ v ∈ w.support, r ≤ G.dist p v

namespace Detour

theorem refl (far : r ≤ G.dist p x) : Detour G p r x x n := ⟨.nil, by simpa⟩

theorem symm : Detour G p r x y n → Detour G p r y x n := fun ⟨w, h⟩ => ⟨w.reverse, by simpa⟩

theorem trans : Detour G p r x y m → Detour G p r y z n → Detour G p r x z (m + n) := fun ⟨w, h⟩ ⟨w', h'⟩ =>
  ⟨w.append w', by simpa using add_le_add h.1 h'.1,
    fun v hv => ((w.mem_support_append_iff w').1 hv).elim (h.2 v) (h'.2 v)⟩

theorem mono (h : Detour G p r x y m) (le : m ≤ n) : Detour G p r x y n := h.imp fun _ => .imp_left (·.trans le)

theorem dist_le : Detour G p r x y n → G.dist x y ≤ n := fun ⟨w, h⟩ => (SimpleGraph.dist_le w).trans h.1

theorem far : Detour G p r x y n → r ≤ G.dist p x := fun ⟨w, h⟩ => h.2 x w.start_mem_support

/-- A geodesic that avoids the ball is a detour between any two of its points. -/
theorem along (hc : IsGraphGeodesic G x y c) (far : ∀ i, r ≤ G.dist p (c i)) (i j : ℕ) :
    Detour G p r (c i) (c j) (G.dist (c i) (c j)) := by
  wlog le : i ≤ j generalizing i j
  · exact G.dist_comm ▸ (this j i (by omega)).symm
  induction j, le using Nat.le_induction with
  | base => exact refl (far i)
  | succ j le ih =>
    obtain lt | ge := lt_or_ge j (G.dist x y)
    · exact (ih.trans (n := 1) ⟨(hc.adj lt).toWalk, by simp [far]⟩).mono
        (by rw [hc.dist_eq i j le, hc.dist_eq i _ (by omega)]; omega)
    · rwa [hc.finish _ (Nat.le_succ_of_le ge), ← hc.finish j ge]

/-- From `2 r` away, a jump of length `r` cannot enter the ball. -/
theorem jump (hG : G.Connected) (close : G.dist x y ≤ r) (far : 2 * r ≤ G.dist p x) : Detour G p r x y r := by
  obtain ⟨c, hc⟩ := exists_isGraphGeodesic hG x y
  have := along (p := p) (r := r) hc (fun i => ?_) 0 (G.dist x y)
  · rw [hc.start, hc.finish _ le_rfl] at this
    exact this.mono close
  · have := hc.dist_start i
    have := triangle_inequalities hG p (c i) x
    omega

end Detour

/-- No walk of length `20 r` leads from one side of a point on a geodesic to the other, while staying `r` away from
that point. -/
def DetoursAreLong (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ {x y c s t s'}, IsGraphGeodesic G x y c → s ≤ t → t ≤ s' → s' ≤ G.dist x y →
    ¬ Detour G (c t) r (c s) (c s') (20 * r)

/-! ## If areas are linear, detours are long -/

/-- Up to an error of `C` on each edge, `U` is an integral of `2 a db`. -/
def Integrates (G : SimpleGraph V) (a b : V → ℕ) (U : V → ℝ) (C : ℕ) : Prop :=
  ∀ u v, G.Adj u v → |U v - U u - (a u + a v) * (b v - b u)| ≤ C

/-- If areas are linear, such an integral exists whenever `a` and `b` change by at most 1 along each edge. Indeed
`2 a db` is the swept area `a db - b da`, plus the increment of `a b`. -/
theorem HasLinearArea.exists_integrates (h : HasLinearArea G) : ∃ C, ∀ a b : V → ℕ,
    (∀ u v, G.Adj u v → a v ≤ a u + 1 ∧ b v ≤ b u + 1) → ∃ U, Integrates G a b U C := by
  refine h.imp fun C area a b short => ?_
  have near {m n : ℕ} (h : m ≤ n + 1) (h' : n ≤ m + 1) : dist (m : ℝ) n ≤ 1 :=
    abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 (mod_cast h), sub_le_iff_le_add'.2 (mod_cast h')⟩
  obtain ⟨P, hP⟩ := area (fun v => (a v, b v)) fun u v adj =>
    max_le (near (short v u adj.symm).1 (short u v adj).1) (near (short v u adj.symm).2 (short u v adj).2)
  exact ⟨fun v => P v + a v * b v, fun u v adj => le_of_eq_of_le (by unfold cross; ring_nf) (hP u v adj)⟩

namespace Integrates

variable {a b : V → ℕ} {U : V → ℝ} {C : ℕ}

/-- Where `a` vanishes, the integral changes slowly. -/
theorem slow (hU : Integrates G a b U C) (w : G.Walk x y) (zero : ∀ v ∈ w.support, a v = 0) :
    U y - U x ≤ C * w.length := by
  induction w with
  | nil => simp
  | @cons u v _ adj w ih =>
    have := le_of_abs_le (hU u v adj)
    push_cast [zero u (by simp), zero v (by simp), SimpleGraph.Walk.length_cons] at this ⊢
    linarith [ih fun v hv => zero v (by simp [hv])]

/-- Let `b` be the distance from `x`. Along a geodesic from `x`, the integral rises at a rate of at least `a - C`. -/
theorem fast (hU : Integrates G a (G.dist x) U C) (hc : IsGraphGeodesic G x y c) (d : ℕ) (le : m ≤ n)
    (fits : n ≤ G.dist x y) (deep : ∀ i, m ≤ i → i < n → d ≤ a (c i)) : (n - m) * (d - C) ≤ U (c n) - U (c m) := by
  induction n, le using Nat.le_induction with
  | base => simp
  | succ n le ih =>
    have := neg_le_of_abs_le (hU _ _ (hc.adj fits))
    rw [hc.dist_start, hc.dist_start, min_eq_left fits, min_eq_left (by omega)] at this
    push_cast at this ⊢
    linarith [ih (by omega) fun i h _ => deep i h (by omega), (Nat.cast_le (α := ℝ)).2 (deep n le n.lt_succ_self),
      (a (c (n + 1))).cast_nonneg (α := ℝ)]

end Integrates

/-- **Detours around large balls are long.** Let `a` be the depth of a vertex in the ball, and `b` its distance from the
start of the geodesic. The integral hardly changes along the detour, but rises steeply along the geodesic. -/
theorem HasLinearArea.detoursAreLong (h : HasLinearArea G) : ∃ R, ∀ r > R, DetoursAreLong G r := by
  obtain ⟨C, integrate⟩ := h.exists_integrates
  -- The `m` steps after the centre gain `m (r - m)`, and the errors on at most `40 r` edges lose only `(m - 1) r`.
  obtain ⟨m, hm⟩ : ∃ m, m = 40 * C + 1 := ⟨_, rfl⟩
  refine ⟨m * m + m, fun r large x y c s t s' hc before after fits detour => ?_⟩
  obtain ⟨U, hU⟩ := integrate (r - G.dist (c t) ·) (G.dist x) fun u v adj => by
    have := adj.diff_dist_adj (u := x)
    have := adj.diff_dist_adj (u := c t)
    omega
  have beyond := detour.symm.far
  have close := detour.dist_le
  rw [hc.dist_eq _ _ (by omega)] at beyond close
  have first := hU.fast hc 0 before (by omega) (by simp)
  have second := hU.fast hc (r - m) (t.le_add_right m) (by omega) fun i h _ => by rw [hc.dist_eq _ _ h]; omega
  have third := hU.fast hc 0 (show t + m ≤ s' by omega) fits (by simp)
  obtain ⟨w, short, far⟩ := detour
  have around := hU.slow w fun v hv => Nat.sub_eq_zero_of_le (far v hv)
  grw [short] at around
  have close : (C : ℝ) * s' ≤ C * (s + 20 * r) := by gcongr; norm_cast; omega
  push_cast [Nat.cast_sub (show m ≤ r by omega)] at first second third around
  rify at large hm
  rw [hm] at second third large
  linarith

/-! ## Triangles -/

/-- The set `A` is a geodesic between `x` and `y`. -/
def IsSide (G : SimpleGraph V) (x y : V) (A : Set V) : Prop := ∃ c, IsGraphGeodesic G x y c ∧ Set.range c = A

theorem IsSide.symm : IsSide G x y A → IsSide G y x A := by
  rintro ⟨c, hc, rfl⟩
  refine ⟨fun i => c (G.dist x y - i), ⟨hc.finish _ le_rfl, fun i hi => ?_, fun i j le => ?_⟩, ?_⟩
  · rw [G.dist_comm, Nat.sub_eq_zero_of_le hi, hc.start]
  · rw [G.dist_comm, hc.dist_eq _ _ (by omega), G.dist_comm (u := y)]
    omega
  · refine (Set.range_comp_subset_range _ c).antisymm fun v hv => ?_
    obtain ⟨i, hi, rfl⟩ := hc.exists_le hv
    exact ⟨G.dist x y - i, congrArg c (Nat.sub_sub_self hi)⟩

/-- Each vertex of `A` is within `r` of `B`. -/
def Within (G : SimpleGraph V) (r : ℕ) (A B : Set V) : Prop := ∀ v ∈ A, ∃ w ∈ B, G.dist v w ≤ r

section

/-! In the next three lemmas, `α`, `β` and `γ` are the sides `xy`, `xz` and `yz` of a geodesic triangle, and the ball is
the one of radius `r` around `α t`. -/

variable {α β γ : ℕ → V} {s t s' i j : ℕ} (long : DetoursAreLong G r) (hG : G.Connected) (hα : IsGraphGeodesic G x y α)
  (hβ : IsGraphGeodesic G x z β) (hγ : IsGraphGeodesic G y z γ)
include hG hα

include long in
/-- Short detours from both sides of the ball cannot lead to the same geodesic outside it, or they would join up. -/
theorem DetoursAreLong.not_same_side {u v : V} (hc : IsGraphGeodesic G u v c) (far : ∀ i, r ≤ G.dist (α t) (c i))
    (left : Detour G (α t) r (α s) (c i) (7 * r)) (right : Detour G (α t) r (α s') (c j) r)
    (order : s ≤ t ∧ t ≤ s' ∧ s' ≤ G.dist x y ∧ s' ≤ s + 4 * r) : False := by
  have := hG.dist_triangle.trans <| add_le_add left.symm.dist_le <|
    hG.dist_triangle.trans <| add_le_add (hα.dist_eq s s' (by omega)).le right.dist_le
  exact long hα (by omega) (by omega) (by omega) <|
    ((left.trans (.along hc far i j)).trans right.symm).mono (by omega)

include hβ hγ

include long in
/-- A detour from `α` to `β` can be continued to `γ`. Follow `β` past the ball, and jump from there to another side.
That side is not `α`, since detours are long. -/
theorem DetoursAreLong.exists_across (ht : t ≤ G.dist x y) (far : ∀ i, r ≤ G.dist (α t) (β i))
    (near : Within G r (Set.range β) (Set.range α ∪ Set.range γ)) (hs : s = t - 2 * r)
    (left : Detour G (α t) r (α s) (β i) r) : ∃ k, Detour G (α t) r (α s) (γ k) (7 * r) := by
  have past : Detour G (α t) r (α s) (β (t + 2 * r)) (6 * r) := by
    refine (left.trans (.along hβ far _ _)).mono ?_
    have lower := (hG.dist_triangle (u := x)).trans (Nat.add_le_add_left left.symm.dist_le _)
    have upper := (hG.dist_triangle (u := x)).trans (Nat.add_le_add_left left.dist_le _)
    rw [hα.dist_start, hβ.dist_start] at lower upper
    obtain le | le := le_total i (t + 2 * r)
    · rw [hβ.dist_eq _ _ le]; omega
    · rw [G.dist_comm, hβ.dist_eq _ _ le]; omega
  obtain le | le := le_total (G.dist x z) (t + 2 * r)
  · rw [hβ.finish _ le, ← hγ.finish _ le_rfl] at past
    exact ⟨_, past.mono (by omega)⟩
  have progress (k) := hG.dist_triangle (u := x) (v := α k) (w := β (t + 2 * r))
  simp only [hα.dist_start, hβ.dist_start] at progress
  obtain ⟨w, hw, close⟩ := near _ ⟨t + 2 * r, rfl⟩
  have across := past.trans (.jump hG close (by have := progress t; omega))
  obtain hw | ⟨k, rfl⟩ := hw
  · obtain ⟨k, hk, rfl⟩ := hα.exists_le hw
    have beyond : t ≤ k := by have := progress k; rw [G.dist_comm] at close; omega
    exact (long hα (by omega) beyond hk (across.mono (by omega))).elim
  · exact ⟨k, across.mono (by omega)⟩

/-- Two jumps that cross over start at most `2 r` apart, or they would give shorter ways to `z`. -/
theorem le_of_jumps_cross (left : G.dist (α s) (γ i) ≤ r) (right : G.dist (α s') (β j) ≤ r) (fits : s' ≤ G.dist x y) :
    s' ≤ s + 2 * r := by
  have via (o) {u v} (h : G.dist u v ≤ r) : G.dist o v ≤ G.dist o u + r := hG.dist_triangle.trans (by gcongr)
  have from_x := (hG.dist_triangle (w := z)).trans (Nat.add_le_add_right (via x left) _)
  have from_y := (hG.dist_triangle (w := z)).trans (Nat.add_le_add_right (via y right) _)
  have to_right := via x (G.dist_comm.trans_le right)
  have to_left := via y (G.dist_comm.trans_le left)
  rw [G.dist_comm (v := α _)] at from_y to_left
  simp only [hα.dist_start, hα.dist_finish, hβ.dist_start, hβ.dist_finish, hγ.dist_start, hγ.dist_finish]
    at from_x from_y to_right to_left
  omega

end

/-- If detours are long, then a triangle that is `r`-slim is slimmer still. Otherwise some point on a side is `r` away
from the others. Go `2r` along that side in both directions, jump to the other sides, and join up along these. -/
theorem DetoursAreLong.slimmer (long : DetoursAreLong G r) (hG : G.Connected) (pos : 0 < r) (hA : IsSide G x y A)
    (hB : IsSide G x z B) (hB' : IsSide G y z B') (nearA : Within G r A (B' ∪ B)) (nearB : Within G r B (A ∪ B')) :
    Within G (r - 1) A (B' ∪ B) := by
  obtain ⟨⟨α, hα, rfl⟩, ⟨β, hβ, rfl⟩, γ, hγ, rfl⟩ := And.intro hA (And.intro hB hB')
  intro p hp
  obtain ⟨t, ht, rfl⟩ := hα.exists_le hp
  by_contra! far
  have farβ (i) : r ≤ G.dist (α t) (β i) := Nat.le_of_pred_lt (far _ (.inr ⟨i, rfl⟩))
  have farγ (i) : r ≤ G.dist (α t) (γ i) := Nat.le_of_pred_lt (far _ (.inl ⟨i, rfl⟩))
  obtain ⟨s, s', hs, hs'⟩ : ∃ s s', s = t - 2 * r ∧ s' = min (t + 2 * r) (G.dist x y) := ⟨_, _, rfl, rfl⟩
  have left : (∃ i, Detour G (α t) r (α s) (β i) r) ∨ 2 * r ≤ t ∧ ∃ i, Detour G (α t) r (α s) (γ i) r := by
    obtain le | le := le_total t (2 * r)
    · exact .inl ⟨0, by simpa only [hs, Nat.sub_eq_zero_of_le le, hα.start, hβ.start] using Detour.refl (farβ 0)⟩
    have away : 2 * r ≤ G.dist (α t) (α s) := by rw [G.dist_comm, hα.dist_eq _ _ (by omega)]; omega
    obtain ⟨_, ⟨i, rfl⟩ | ⟨i, rfl⟩, close⟩ := nearA _ ⟨s, rfl⟩
    exacts [.inr ⟨le, i, .jump hG close away⟩, .inl ⟨i, .jump hG close away⟩]
  have right : ∃ j, Detour G (α t) r (α s') (β j) r ∨ Detour G (α t) r (α s') (γ j) r := by
    obtain le | le := le_total (G.dist x y) (t + 2 * r)
    · exact ⟨0, .inr (by simpa only [hα.finish s' (by omega), hγ.start] using Detour.refl (farγ 0))⟩
    have away : 2 * r ≤ G.dist (α t) (α s') := by rw [hα.dist_eq _ _ (by omega)]; omega
    obtain ⟨_, ⟨j, rfl⟩ | ⟨j, rfl⟩, close⟩ := nearA _ ⟨s', rfl⟩
    exacts [⟨j, .inr (.jump hG close away)⟩, ⟨j, .inl (.jump hG close away)⟩]
  obtain ⟨⟨i, left⟩ | ⟨room, i, left⟩, j, right | right⟩ := And.intro left right
  · exact long.not_same_side hG hα hβ farβ (left.mono (by omega)) right (by omega)
  · obtain ⟨k, across⟩ := long.exists_across hG hα hβ hγ ht farβ nearB hs left
    exact long.not_same_side hG hα hγ farγ across right (by omega)
  · have close := le_of_jumps_cross hG hα hβ hγ left.dist_le right.dist_le (by omega)
    have beyond := right.far.trans_eq (hα.dist_eq t s' (by omega))
    omega
  · exact long.not_same_side hG hα hγ farγ (left.mono (by omega)) right (by omega)

/-- **A connected graph in which areas are linear is hyperbolic.** -/
theorem HasLinearArea.isHyperbolic (h : HasLinearArea G) (hG : G.Connected) : IsHyperbolic G := by
  obtain ⟨R, long⟩ := h.detoursAreLong
  have slim {x y z A B C} (hA : IsSide G x y A) (hB : IsSide G y z B) (hC : IsSide G z x C) (n : ℕ) :
      Within G (R + n) A (B ∪ C) → Within G (R + n) B (C ∪ A) → Within G (R + n) C (A ∪ B) → Within G R A (B ∪ C) := by
    induction n with
    | zero => exact fun h _ _ => h
    | succ n ih =>
      have long : DetoursAreLong G (R + n + 1) := long _ (by omega)
      exact fun a b c => ih (long.slimmer hG (by omega) hA hC.symm hB a c)
        (long.slimmer hG (by omega) hB hA.symm hC b a) (long.slimmer hG (by omega) hC hB.symm hA c b)
  -- To begin with, no side is farther from the next than its own length.
  have start {x y z A B C} (hA : IsSide G x y A) (hB : IsSide G y z B) {n} (le : G.dist x y ≤ n) :
      Within G n A (B ∪ C) := by
    obtain ⟨⟨α, hα, rfl⟩, β, hβ, rfl⟩ := And.intro hA hB
    exact Set.forall_mem_range.2 fun i => ⟨y, .inl ⟨0, hβ.start⟩, by rw [hα.dist_finish]; omega⟩
  choose c hc using exists_isGraphGeodesic hG
  have side (x y) : IsSide G x y (Set.range (c x y)) := ⟨_, hc x y, rfl⟩
  refine isHyperbolic_of_slim hG hc (δ := R) fun x y z => ?_
  rw [Set.union_comm]
  exact slim (side x y) (side z y).symm (side x z).symm (G.dist x y + G.dist y z + G.dist z x)
    (start (side x y) (side z y).symm (by omega)) (start (side z y).symm (side x z).symm (by omega))
    (start (side x z).symm (side x y) (by omega))

end HyperbolicNonsofic
