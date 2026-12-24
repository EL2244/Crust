import FourSphere.Sliding.Twists
import FourSphere.Homotopy.Gluing

/-!
# Dragging a point along a path

Cut a path into short pieces, and carry a point along each piece by a homeomorphism of a small ball. Up to twists, the
product depends only on the homotopy class of the path. Since our open sets lie in `ℝ⁴`, there is also a preferred way
to drag, without twisting. This is what keeps the framings of circles under control.
-/
namespace FourSphere.Sliding

open Set Metric Equiv

variable {G : Type} [Group G] {U U' B B' : Set (R 4)} {h k : Perm (R 4)} {x : R 4}

/-- A ball that lies well inside `U`. -/
def IsSmall (U B : Set (R 4)) : Prop := ∃ c r, 0 < r ∧ B = ball c r ∧ ball c (4 * r) ⊆ U

theorem exists_isSmall (hU : IsOpen U) (hx : x ∈ U) : ∃ B : {B // IsSmall U B}, x ∈ B.1 :=
  let ⟨r, pos, sub⟩ := Metric.isOpen_iff.1 hU x hx
  ⟨⟨_, x, r / 4, by linarith, rfl, (ball_subset_ball (by linarith)).trans sub⟩, mem_ball_self (by linarith)⟩

namespace IsSmall

theorem isOpen : IsSmall U B → IsOpen B := by rintro ⟨c, r, -, rfl, -⟩; exact isOpen_ball

theorem subset : IsSmall U B → B ⊆ U := by
  rintro ⟨c, r, pos, rfl, sub⟩
  exact (ball_subset_ball (by linarith)).trans sub

theorem convex : IsSmall U B → Convex ℝ B := by rintro ⟨c, r, -, rfl, -⟩; exact convex_ball c r

theorem mono (hB : IsSmall U B) (sub : U ⊆ U') : IsSmall U' B :=
  let ⟨c, r, pos, e, h⟩ := hB
  ⟨c, r, pos, e, h.trans sub⟩

theorem isSlide (hB : IsSmall U B) (hk : IsMove B k) : IsSlide U k := by
  have := hB.subset
  obtain ⟨c, r, -, rfl, -⟩ := hB
  exact .of_ball hk this

theorem isTwist (hB : IsSmall U B) (hU : IsOpen U) (hk : IsMove B k) (hx : x ∈ B) (fixed : k x = x) :
    IsTwist U x k := by
  obtain ⟨c, r, pos, rfl, sub⟩ := hB
  obtain ⟨s, large, small⟩ := exists_rat_btwn (show 2 * r < 3 * r by linarith)
  rw [mem_ball] at hx
  exact .of_cube (s := s) hU (by linarith)
    (fun y hy => sub (mem_ball.2 (by linarith [mem_closedBall.1 hy, dist_triangle y x c])))
    (hk.mono fun y hy => mem_closedBall.2 (by linarith [mem_ball.1 hy, dist_triangle_right y x c])) fixed

end IsSmall

/-- The homeomorphism drags a rational point along the path, by small steps inside `U`. -/
inductive Drags (U : Set (R 4)) : Perm (R 4) → ∀ {x y : U}, Path x y → Prop
  | step {B : Set (R 4)} {k : Perm (R 4)} {x y : U} {p : Path x y} :
    IsSmall U B → IsMove B k → IsRational x.1 → IsRational y.1 → k x = y → (∀ t, ↑(p t) ∈ B) → Drags U k p
  | trans {h k : Perm (R 4)} {x y z : U} {p : Path x y} {q : Path y z} :
    Drags U h p → Drags U k q → Drags U (k * h) (p.trans q)

variable {b x y : U}

theorem trans_mem {p : Path b x} {q : Path x y} (hp : ∀ t, ↑(p t) ∈ B) (hq : ∀ t, ↑(q t) ∈ B) (t) : ↑(p.trans q t) ∈ B := by
  obtain ⟨s, e⟩ | ⟨s, e⟩ := (p.trans_range q).subset ⟨t, rfl⟩
  exacts [e ▸ hp s, e ▸ hq s]

namespace Drags

variable {p : Path x y}

theorem isSlide (d : Drags U h p) : IsSlide U h := by
  induction d with
  | step hB hk => exact hB.isSlide hk
  | trans _ _ hh hk => exact hk.mul hh

theorem apply_eq (d : Drags U h p) : h x = y := by
  induction d with
  | step _ _ _ _ e => exact e
  | trans _ _ hh hk => rw [Perm.mul_apply, hh, hk]

theorem mono (d : Drags U h p) (sub : U ⊆ U') : Drags U' h (p.mono sub) := by
  induction d with
  | step hB hk hx hy e inside => exact step (hB.mono sub) hk hx hy e inside
  | trans _ _ hh hk => rw [Path.mono_trans]; exact hh.trans hk

theorem one (hU : IsOpen U) (rb : IsRational b.1) : Drags U 1 (.refl b) :=
  let ⟨B, mem⟩ := exists_isSmall hU b.2
  step B.2 .one rb rb rfl fun _ => mem

end Drags

/-! ## Every loop can be dragged along -/

theorem IsSmall.exists_drags (hB : IsSmall U B) (p : Path x y) (inside : ∀ t, ↑(p t) ∈ B) (hx : IsRational x.1)
    (hy : IsRational y.1) : ∃ k, Drags U k p :=
  let ⟨k, hk, e⟩ := exists_slide_apply_eq hB.convex hB.isOpen (p.source_mem inside) (p.target_mem inside) hx hy
  ⟨k, .step hB hk.isMove hx hy e inside⟩

theorem exists_drags (m : Marking U G) (hU : IsOpen U) (b : U) (rb : IsRational b.1) (g : G) :
    ∃ (h : _) (p : Path b b), Drags U h p ∧ m.hol p = g := by
  -- Only rational points can be reached, so we stop short of the end of the path, in the same small ball.
  let Reached (x : U) (g : G) : Prop := ∃ (z : U) (h B : _) (p : Path b z) (rest : Path z x),
    Drags U h p ∧ IsRational z.1 ∧ IsSmall U B ∧ (∀ t, ↑(rest t) ∈ B) ∧ m.hol p * m.hol rest = g
  obtain ⟨loop, rfl⟩ := m.surjective b b g
  have extend : ∀ g, Reached b g → Reached b (g * m.hol loop) := by
    refine Path.induction_on_cover (U := fun B : {B // IsSmall U B} => B.1)
      (P := fun {x y} q => ∀ g, Reached x g → Reached y (g * m.hol q)) (fun B => .of_isOpen B.2.isOpen B.2.subset)
      (fun _ => exists_isSmall hU) ?_ (fun p q hp hq g h => ?_) (fun e h => m.hol_homotopic e ▸ h) loop
    · rintro ⟨B', hB'⟩ x y q inside' _ ⟨z, h, B, p, rest, drags, rz, hB, inside, rfl⟩
      have both : ↑x ∈ B ∩ B' := ⟨rest.target_mem inside, q.source_mem inside'⟩
      obtain ⟨z', rz', mem⟩ := exists_isRational_mem (hB.isOpen.inter hB'.isOpen) both
      let e := (hB.convex.inter hB'.convex).path ⟨x, both⟩ ⟨z', mem⟩
      let aside : Path x ⟨z', hB.subset mem.1⟩ := e.mono fun _ h => hB.subset h.1
      obtain ⟨k, hk⟩ := hB.exists_drags (rest.trans aside) (trans_mem inside fun t => (e t).2.1) rz rz'
      exact ⟨_, _, B', _, aside.symm.trans q, drags.trans hk, rz', hB', trans_mem (fun _ => (e _).2.2) inside',
        by simp [m.hol_trans, m.hol_symm, mul_assoc]⟩
    · rw [m.hol_trans, ← mul_assoc]
      exact hq _ (hp g h)
  obtain ⟨B, mem⟩ := exists_isSmall hU b.2
  obtain ⟨z, h, B', p, rest, drags, rz, hB', inside, e⟩ :=
    extend 1 ⟨b, 1, B, _, .refl b, .one hU rb, rb, B.2, fun _ => mem, by rw [m.hol_refl, mul_one]⟩
  obtain ⟨k, hk⟩ := hB'.exists_drags rest inside rz rb
  exact ⟨_, _, drags.trans hk, by rw [m.hol_trans, e, one_mul]⟩

/-- A point can be dragged around any loop without twisting: whatever twist is seen in `ℝ⁴` is undone on the spot. -/
theorem exists_drags_untwisted (m : Marking U G) (hU : IsOpen U) (b : U) (rb : IsRational b.1) (g : G) :
    ∃ (h : _) (p : Path b b), Drags U h p ∧ m.hol p = g ∧ IsSlide (univ \ {b.1}) h := by
  obtain ⟨h, p, drags, rfl⟩ := exists_drags m hU b rb g
  obtain ⟨B, mem⟩ := exists_isSmall hU b.2
  obtain ⟨l, hl, twist⟩ := (isTwist_univ drags.isSlide.isMove drags.apply_eq).localize B B.2.isOpen mem
  have undo : Drags U (l⁻¹ * h)⁻¹ (.refl b) := .step B.2 twist.inv rb rb
    ((symm_apply_eq _).2 (by rw [Perm.mul_apply, drags.apply_eq, hl.inv.isMove.apply_eq fun h => h.2 rfl])) fun _ => mem
  exact ⟨l, (Path.refl b).trans p, by simpa using undo.trans drags, by rw [m.hol_trans, m.hol_refl, one_mul], hl⟩

/-! ## Dragging around a loop that can be shrunk -/

/-- A cocycle on the rational points of small balls extends to a holonomy. -/
theorem exists_holonomy (hU : IsOpen U) (d : R 4 → R 4 → G)
    (cocycle : ∀ B, IsSmall U B → ∀ {x y z}, IsRational x ∧ x ∈ B → IsRational y ∧ y ∈ B → IsRational z ∧ z ∈ B →
      d x y * d y z = d x z) :
    ∃ m : Holonomy U G, ∀ B, IsSmall U B → ∀ {x y : U} (p : Path x y), (∀ t, ↑(p t) ∈ B) →
      IsRational x.1 → IsRational y.1 → m.hol p = d x y := by
  -- Going from one ball to another, it does not matter at which common point we change.
  have change {B B' x y z z'} (hB : IsSmall U B) (hB' : IsSmall U B') (hx : IsRational x ∧ x ∈ B)
      (hy : IsRational y ∧ y ∈ B') (hz : IsRational z ∧ z ∈ B ∩ B') (hz' : IsRational z' ∧ z' ∈ B ∩ B') :
      d x z * d z y = d x z' * d z' y := by
    rw [← cocycle B hB hx ⟨hz.1, hz.2.1⟩ ⟨hz'.1, hz'.2.1⟩, mul_assoc, cocycle B' hB' ⟨hz.1, hz.2.2⟩ ⟨hz'.1, hz'.2.2⟩ hy]
  -- Every ball gets a rational centre, and every point a ball and a rational proxy in it.
  have (B : {B // IsSmall U B}) : ∃ c, IsRational c ∧ c ∈ B.1 := by
    obtain ⟨_, c, r, pos, rfl, _⟩ := B
    exact exists_isRational_near c pos
  choose centre hc using this
  have (x) (hx : x ∈ U) : ∃ W y, IsSmall U W ∧ x ∈ W ∧ (IsRational y ∧ y ∈ W) ∧ (IsRational x → y = x) := by
    obtain ⟨W, mem⟩ := exists_isSmall hU hx
    obtain ⟨y, hy⟩ := exists_isRational_mem W.2.isOpen mem
    by_cases h : IsRational x
    exacts [⟨W, x, W.2, mem, ⟨h, mem⟩, fun _ => rfl⟩, ⟨W, y, W.2, mem, hy, fun e => (h e).elim⟩]
  choose! W proxy hW mem hp self using this
  have (B : {B // IsSmall U B}) (x) (hx : x ∈ B.1) :
      ∃ a, ∀ z, IsRational z ∧ z ∈ B.1 ∩ W x → a = d (centre B) z * d z (proxy x) := by
    have hU := B.2.subset hx
    obtain ⟨z, hz⟩ := exists_isRational_mem (B.2.isOpen.inter (hW x hU).isOpen) ⟨hx, mem x hU⟩
    exact ⟨_, fun _ => change B.2 (hW x hU) (hc B) (hp x hU) hz⟩
  choose! a ha using this
  obtain ⟨m, hm⟩ := Holonomy.exists_of_potentials (X := U) (U := fun B : {B // IsSmall U B} => B.1)
    (fun B => .of_isOpen B.2.isOpen B.2.subset) (fun _ => exists_isSmall hU) a fun B B' x hx => by
      have xU := B.2.subset hx.1
      refine ⟨W x, (hW x xU).isOpen, mem x xU, fun y near hy => ?_⟩
      have yU := B.2.subset hy.1
      obtain ⟨z, rz, ⟨zB, zB'⟩, zx, zy⟩ := exists_isRational_mem
        ((B.2.isOpen.inter B'.2.isOpen).inter ((hW x xU).isOpen.inter (hW y yU).isOpen)) ⟨hy, near, mem y yU⟩
      rw [ha B x hx.1 z ⟨rz, zB, zx⟩, ha B y hy.1 z ⟨rz, zB, zy⟩, ha B' x hx.2 z ⟨rz, zB', zx⟩,
        ha B' y hy.2 z ⟨rz, zB', zy⟩]
      simp [mul_assoc]
  refine ⟨m, fun B hB x y p inside rx ry => ?_⟩
  have at_rational {x} (hx : x ∈ B) (rx : IsRational x) : a ⟨B, hB⟩ x = d (centre ⟨B, hB⟩) x := by
    rw [ha ⟨B, hB⟩ x hx x ⟨rx, hx, mem x (hB.subset hx)⟩, self x (hB.subset hx) rx,
      cocycle B hB (hc _) ⟨rx, hx⟩ ⟨rx, hx⟩]
  have hx := p.source_mem inside
  have hy := p.target_mem inside
  rw [hm ⟨B, hB⟩ p inside, at_rational hx rx, at_rational hy ry, ← cocycle B hB (hc _) ⟨rx, hx⟩ ⟨ry, hy⟩,
    inv_mul_cancel_left]

/-- Two small steps from one rational point to another differ by twists. -/
theorem TwistClass.val_eq {b x : R 4} (c : TwistClass U b G) (hU : IsOpen U) (hB : IsSmall U B) (hB' : IsSmall U B')
    (hh : IsMove B h) (hk : IsMove B' k) (hx : x ∈ B ∩ B') (e : k x = h x) (rx : IsRational x)
    (ry : IsRational (h x)) : c.val x h = c.val x k := by
  obtain ⟨l, hl, lands⟩ := exists_slide_apply_eq (hB.convex.inter hB'.convex) (hB.isOpen.inter hB'.isOpen) hx
    ⟨hh.mem_iff.2 hx.1, e ▸ hk.mem_iff.2 hx.2⟩ rx ry
  have same {B h} (hB : IsSmall U B) (hh : IsMove B h) (hl : IsMove B l) (hx : x ∈ B) (e : l x = h x) :
      c.val x h = c.val x l := by
    have twist := hB.isTwist hU (hl.inv.mul hh) hx (l.symm_apply_eq.2 e.symm)
    have := c.mul x twist.isMove (hl.mono hB.subset)
    rwa [mul_inv_cancel_left, c.eq_one twist, twist.fixed, one_mul] at this
  rw [same hB hh (hl.isMove.mono inter_subset_left) hx.1 lands,
    same hB' hk (hl.isMove.mono inter_subset_right) hx.2 (lands.trans e.symm)]

/-- **Dragging a point around a loop that can be shrunk is only a twist.** -/
theorem Drags.isTwist {p : Path b b} (drags : Drags U h p) (hU : IsOpen U) (null : p.Homotopic (.refl b)) :
    IsTwist U b h := by
  obtain ⟨c⟩ := nonempty_twistClass U b
  have (x y) (rx : IsRational x) (ry : IsRational y) :
      ∃ d, ∀ B k, IsSmall U B → IsMove B k → x ∈ B → k x = y → d = c.val x k := by
    by_cases ex : ∃ B k, IsSmall U B ∧ IsMove B k ∧ x ∈ B ∧ k x = y
    · obtain ⟨B, h, hB, hh, hx, rfl⟩ := ex
      exact ⟨_, fun B' k hB' hk hx' e => c.val_eq hU hB hB' hh hk ⟨hx, hx'⟩ e rx ry⟩
    · exact ⟨1, fun B k hB hk hx e => (ex ⟨B, k, hB, hk, hx, e⟩).elim⟩
  choose! d hd using this
  obtain ⟨m, hm⟩ := exists_holonomy hU d fun B hB x y z hx hy hz => by
    obtain ⟨h, hh, rfl⟩ := exists_slide_apply_eq hB.convex hB.isOpen hx.2 hy.2 hx.1 hy.1
    obtain ⟨k, hk, rfl⟩ := exists_slide_apply_eq hB.convex hB.isOpen hy.2 hz.2 hy.1 hz.1
    rw [hd _ _ hx.1 hy.1 B h hB hh.isMove hx.2 rfl, hd _ _ hy.1 hz.1 B k hB hk.isMove hy.2 rfl,
      hd _ _ hx.1 hz.1 B (k * h) hB (hk.mul hh).isMove hx.2 rfl,
      c.mul x (hh.isMove.mono hB.subset) (hk.isMove.mono hB.subset)]
  have val_eq {h} {x y : U} {p : Path x y} (drags : Drags U h p) : c.val x h = m.hol p := by
    induction drags with
    | step hB hk rx ry e inside => rw [hm _ hB _ inside rx ry, hd _ _ rx ry _ _ hB hk (Path.source_mem _ inside) e]
    | trans first second ih ih' =>
      rw [c.mul _ first.isSlide.isMove second.isSlide.isMove, first.apply_eq, ih, ih', m.hol_trans]
  exact c.isTwist drags.isSlide.isMove drags.apply_eq (by rw [val_eq drags, m.hol_homotopic null, m.hol_refl])

end FourSphere.Sliding
