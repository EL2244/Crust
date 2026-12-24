import MappingClasses.Closed.Singular.Levels

/-!
# The median of a tile settles at the singular point

An arc of the circle is a *trap* for `ψ` if the forward orbit of some interval stays in it, and `ψ` is *principal* if it
has three disjoint traps. A lift that fixes a singular point and its prongs is principal, since it has at least three
attracting points. But the notion is wider, and includes the identity and the lifts in `Reducible`.

By Sperner's lemma, the corners of some tile end up in three different arcs. Follow the median of the images of these
corners. It changes only when one of them overtakes a corner of the median, and that corner is then the end of a leaf
through the singular point. Since those leaves have few slopes (`Levels`), the median soon stands still for one step.
This is how we recognize a singular point, where the paper uses the regions of a grid (Lemma 8.9).
-/

noncomputable section

namespace MappingClasses.Singular

open Equiv Filter

variable {α : Type*} [LinearOrder α] {G : Subgroup (Perm α)} {Tile : α → α → α → Prop} {K : ℕ} {ψ : Perm α}
  {a b c u v w x y z : α}

/-- The forward orbit of some interval stays between `u` and `v`. -/
def Traps (ψ : Perm α) (u v : α) : Prop := ∃ x y, x ≠ y ∧ ∀ z, Ccw x z y → ∀ n : ℕ, Ccw u ((ψ ^ n) z) v

/-- Three disjoint arcs of the circle are traps. -/
def IsPrincipal (ψ : Perm α) : Prop :=
  ∃ a a' b b' c c', (Ccw a b c ∧ Ccw a a' b ∧ Ccw b b' c ∧ Ccw c c' a) ∧ Traps ψ a a' ∧ Traps ψ b b' ∧ Traps ψ c c'

/-- A conjugate of a principal map is principal. -/
theorem IsPrincipal.map {β : Type*} [LinearOrder β] {ψ' : Perm β} (h : IsPrincipal ψ) (e : α ≃ β)
    (he : PreservesOrder e) (commutes : ∀ x, e (ψ x) = ψ' (e x)) : IsPrincipal ψ' := by
  have power (n : ℕ) (x : α) : e ((ψ ^ n) x) = (ψ' ^ n) (e x) := Function.Semiconj.iterate_right commutes n x
  have traps {u v : α} : Traps ψ u v → Traps ψ' (e u) (e v) := fun ⟨x, y, ne, stays⟩ =>
    ⟨e x, e y, e.injective.ne ne, e.surjective.forall.2 fun z hz n => power n z ▸ he (stays z (he.ccw_iff.1 hz) n)⟩
  obtain ⟨_, _, _, _, _, _, ⟨h₀, h₁, h₂, h₃⟩, t₁, t₂, t₃⟩ := h
  exact ⟨_, _, _, _, _, _, ⟨he h₀, he h₁, he h₂, he h₃⟩, traps t₁, traps t₂, traps t₃⟩

/-- The images of some tile after `j` and after `j + 1` steps have the same median. -/
def Settles (Tile : α → α → α → Prop) (ψ : Perm α) (j : ℕ) : Prop :=
  ∃ x y z a b c, Tile x y z ∧ IsMedian Tile ((ψ ^ j) x) ((ψ ^ j) y) ((ψ ^ j) z) a b c ∧
    IsMedian Tile ((ψ ^ (j + 1)) x) ((ψ ^ (j + 1)) y) ((ψ ^ (j + 1)) z) a b c

/-- The arc from `x` to `y` does not shrink to a point under `ψ`. Its ends lie in different basins, and if they move
towards each other, then a corner lies between these basins. -/
structure Distant (Tile : α → α → α → Prop) (ψ : Perm α) (x y : α) : Prop where
  notMem : x ∉ basin ψ y
  between : x < ψ x → ψ y < y → ∃ u, Corner Tile u ∧ Between ψ x y u

/-- The points whose orbits end up between `u` and `v`. -/
def attracted (ψ : Perm α) (u v : α) : Set α := {z | ∀ᶠ n : ℕ in atTop, Ccw u ((ψ ^ n) z) v}

section Increasing

variable (t : IsTiling G Tile K) (hψ : StrictMono ψ) (moves : ∀ z, Corner Tile z → ψ z ≠ z)
  (normal : ∀ γ ∈ G, ∀ n : ℤ, ψ ^ n * γ * (ψ ^ n)⁻¹ ∈ G)

include hψ

/-! ## A tile around the singular point -/

private theorem same_side (moves : ψ u ≠ u) (hz : z ∈ basin ψ y) : ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    u < (ψ ^ m) y ∧ u < (ψ ^ n) z ∨ (ψ ^ m) y < u ∧ (ψ ^ n) z < u := by
  obtain h | h := eventually_same_side hψ moves hz
  · exact h.mono fun _ hm => h.mono fun _ hn => .inl ⟨hm.1, hn.2⟩
  · exact h.mono fun _ hm => h.mono fun _ hn => .inr ⟨hm.1, hn.2⟩

theorem mem_attracted (hu : ψ u ≠ u) (hv : ψ v ≠ v) (hy : y ∈ attracted ψ u v) (hz : z ∈ basin ψ y) :
    z ∈ attracted ψ u v := by
  obtain ⟨m, hm, h₁, h₂⟩ := (Eventually.and hy ((same_side hψ hu hz).and (same_side hψ hv hz))).exists
  exact (h₁.and h₂).mono fun n hn => by by_picture [hm, hn]

include moves

/-- Points that end up in different arcs are distant. -/
theorem distant_of_attracted (h : Ccw u v w) (hu : Corner Tile u) (hv : Corner Tile v) (hx : x ∈ attracted ψ u v)
    (hy : y ∈ attracted ψ v w) : Distant Tile ψ x y := by
  have yx : y ∉ basin ψ x := fun mem => by
    obtain ⟨n, hn⟩ := (Eventually.and (mem_attracted hψ (moves u hu) (moves v hv) hx mem) hy).exists
    by_picture [h, hn]
  have xy := mt (basin_symm hψ) yx
  have orbit (z : α) (n : ℕ) := pow_mem_basin hψ (mem_basin_self (y := z)) n
  refine ⟨xy, fun up down => ⟨v, hv, ?_⟩⟩
  have vx : v ∉ basin ψ x := fun mem => by
    obtain ⟨n, hn⟩ := ((Eventually.and hx hy).and (eventually_gt hψ up mem_basin_self mem)).exists
    by_picture [h, hn, basin_side mem (orbit x n) (notMem_basin hψ yx (orbit y n))]
  have vy : v ∉ basin ψ y := fun mem => by
    obtain ⟨n, hn⟩ := ((Eventually.and hx hy).and (eventually_lt hψ down mem_basin_self mem)).exists
    by_picture [h, hn, basin_side mem (orbit y n) (notMem_basin hψ xy (orbit x n))]
  obtain ⟨n, hn⟩ := (Eventually.and hx hy).exists
  have : Ccw ((ψ ^ n) x) v ((ψ ^ n) y) := by by_picture [h, hn]
  have := basin_ccw this (orbit x n) mem_basin_self vx (notMem_basin hψ yx (orbit y n))
  exact between_of_ccw hψ (basin_ccw this.rotate.rotate (orbit y n) mem_basin_self xy vy).rotate xy vx vy

theorem ample_attracted (hu : Corner Tile u) (hv : Corner Tile v) (corner : Corner Tile x) (h : Ccw u v w)
    (hx : x ∈ attracted ψ u v) (hy : y ∈ attracted ψ v w) : Ample Tile (attracted ψ u v) := by
  have next (z : α) : ψ z ∈ basin ψ z := by simpa using pow_mem_basin hψ mem_basin_self 1
  refine ample_of_invariant (p := y) (by simpa using preservesOrder_zpow hψ 1) moves
    (fun z => ⟨fun hz => ?_, fun hz => ?_⟩) corner hx fun hy' => ?_
  · exact mem_attracted hψ (moves u hu) (moves v hv) hz (basin_symm hψ (next z))
  · exact mem_attracted hψ (moves u hu) (moves v hv) hz (next z)
  · obtain ⟨n, hn⟩ := (Eventually.and hy hy').exists
    by_picture [h, hn]

include t

/-- Colour each point by the arc in which its orbit ends up, and take a tile that has all three colours. -/
theorem exists_distant (h : Ccw u v w) (hu : Corner Tile u) (hv : Corner Tile v) (hw : Corner Tile w)
    (hx : Corner Tile x ∧ x ∈ attracted ψ u v) (hy : Corner Tile y ∧ y ∈ attracted ψ v w)
    (hz : Corner Tile z ∧ z ∈ attracted ψ w u) :
    ∃ x y z, Tile x y z ∧ Distant Tile ψ x y ∧ Distant Tile ψ y z ∧ Distant Tile ψ z x := by
  have ccw (a) (ha : a ∈ attracted ψ u v) (b) (hb : b ∈ attracted ψ v w) (c) (hc : c ∈ attracted ψ w u) :
      Ccw a b c := by
    obtain ⟨n, hn⟩ := (Eventually.and ha (Eventually.and hb hc)).exists
    refine (preservesOrder_zpow hψ n).ccw_iff.1 ?_
    rw [zpow_natCast]
    by_picture [h, hn]
  have cover (p : α) : p ∈ attracted ψ u v ∨ p ∈ attracted ψ v w ∨ p ∈ attracted ψ w u := by
    have side {u : α} (hu : Corner Tile u) := same_side hψ (moves u hu) (mem_basin_self (y := p))
    obtain ⟨m, h₁, h₂, h₃⟩ := ((side hu).and ((side hv).and (side hw))).exists
    have ne {u : α} (h : ∀ᶠ n : ℕ in atTop, u < (ψ ^ m) p ∧ u < (ψ ^ n) p ∨ (ψ ^ m) p < u ∧ (ψ ^ n) p < u) :
        u ≠ (ψ ^ m) p := h.exists.elim fun _ h => h.elim (·.1.ne) (·.1.ne')
    obtain c | c | c : Ccw u ((ψ ^ m) p) v ∨ Ccw v ((ψ ^ m) p) w ∨ Ccw w ((ψ ^ m) p) u := by
      by_picture [h, ne h₁, ne h₂, ne h₃]
    · exact .inl ((h₁.and h₂).mono fun n hn => by by_picture [c, hn])
    · exact .inr (.inl ((h₂.and h₃).mono fun n hn => by by_picture [c, hn]))
    · exact .inr (.inr ((h₃.and h₁).mono fun n hn => by by_picture [c, hn]))
  obtain ⟨a, ha, b, hb, c, hc, tile⟩ := t.exists_tile ccw cover (ample_attracted hψ moves hu hv hx.1 h hx.2 hy.2)
    (ample_attracted hψ moves hv hw hy.1 h.rotate hy.2 hz.2)
    (ample_attracted hψ moves hw hu hz.1 h.rotate.rotate hz.2 hx.2)
  exact ⟨a, b, c, tile, distant_of_attracted hψ moves h hu hv ha hb, distant_of_attracted hψ moves h.rotate hv hw hb hc,
    distant_of_attracted hψ moves h.rotate.rotate hw hu hc ha⟩

/-! ## How the median moves -/

include normal in
/-- If two corners of the tile move towards each other, then a strip begins at the side between them. -/
theorem isStrip (tile : Tile x y z) (distant : Distant Tile ψ x y) (hz : Between ψ y x z) (up : x < ψ x)
    (down : ψ y < y) : IsStrip G Tile ψ x y := by
  refine ⟨hψ, normal, up, down, ⟨x, mem_basin_self, y, mem_basin_self, z, hz, tile⟩, ?_⟩
  obtain ⟨u, corner, hu⟩ := distant.between up down
  have keeps : PreservesOrder ψ := by simpa using preservesOrder_zpow hψ 1
  have basin_iff (x p : α) : ψ p ∈ basin ψ x ↔ p ∈ basin ψ x := by simpa using zpow_mem_basin_iff hψ 1
  have between_iff (x y p : α) : Between ψ x y (ψ p) ↔ Between ψ x y p :=
    ⟨fun h => by simpa using between_zpow hψ h (-1), fun h => by simpa using between_zpow hψ h 1⟩
  -- The given tile is the top of the strip, and Sperner's lemma gives the bottom.
  obtain ⟨q, hq, p, hp, b, hb : Between ψ x y b, found⟩ := t.exists_tile (A := basin ψ y)
    (B := {p | p ∈ basin ψ x ∨ Between ψ y x p}) (C := {b | Between ψ x y b})
    (fun q hq p hp b (hb : Between ψ x y b) => hp.elim (fun hp => (hb p hp q hq).rotate.rotate) fun hp => by
      by_picture [hp q hq x mem_basin_self, hb x mem_basin_self q hq])
    (fun p => by
      refine or_iff_not_imp_left.2 fun py => or_assoc.2 (or_iff_not_imp_left.2 fun px => ?_)
      have ne {x p : α} (h : p ∉ basin ψ x) : p ≠ x := fun e => h (e ▸ mem_basin_self)
      exact (show Ccw y p x ∨ Ccw x p y by by_picture [ne px, ne py, ne distant.notMem]).imp
        (between_of_ccw hψ · (mt (basin_symm hψ) distant.notMem) py px) (between_of_ccw hψ · distant.notMem px py))
    (ample_of_invariant keeps moves (basin_iff y) ⟨_, _, t.rotate tile⟩ mem_basin_self distant.notMem)
    (ample_of_invariant (p := y) keeps moves (fun p => or_congr (basin_iff x p) (between_iff y x p)) ⟨_, _, tile⟩
      (.inl mem_basin_self) fun h => h.elim (mt (basin_symm hψ) distant.notMem) (·.notMem_left mem_basin_self))
    (ample_of_invariant (p := x) keeps moves (between_iff x y) corner hu (Between.notMem_left · mem_basin_self))
  refine ⟨q, hq, p, hp.resolve_right fun hp => ?_, b, hb, found⟩
  exact t.not_linked tile (t.rotate found)
    (.inr ⟨hb x mem_basin_self y mem_basin_self, hp y mem_basin_self x mem_basin_self⟩)

/-- Let the corner `a` of the median be overtaken in step `j`. Then `x` and `y` move towards each other, and `a` is the
end of a leaf of their strip, in the `j`-th period of one of the two basins. -/
theorem overtaken (tile : Tile x y z) (xy : x ∉ basin ψ y) (hz : Between ψ y x z) {j : ℤ} (pos : 0 < j)
    (median : IsMedian Tile ((ψ ^ j) x) ((ψ ^ j) y) ((ψ ^ j) z) a b c)
    (passed : ¬ OnArc ((ψ ^ (j + 1)) x) ((ψ ^ (j + 1)) y) a) : (x < ψ x ∧ ψ y < y) ∧
      (((ψ ^ (j + 1)) y ≤ a ∧ a ≤ (ψ ^ j) y ∧ ∃ p ∈ basin ψ x, Leaf Tile p a) ∨
        (ψ ^ j) x ≤ a ∧ a ≤ (ψ ^ (j + 1)) x ∧ ∃ q ∈ basin ψ y, Leaf Tile q a) := by
  have yx := mt (basin_symm hψ) xy
  have orbit (z : α) (n : ℤ) := zpow_mem_basin hψ (mem_basin_self (y := z)) n
  have hzj := between_zpow hψ hz j
  have direction {p : α} (corner : Corner Tile p) :
      ψ p < p ∧ (ψ ^ (j + 1)) p < (ψ ^ j) p ∧ (ψ ^ j) p < p ∨
        p < ψ p ∧ p < (ψ ^ j) p ∧ (ψ ^ j) p < (ψ ^ (j + 1)) p := by
    obtain down | up := lt_or_gt_of_ne (moves p corner)
    · exact .inl ⟨down, zpow_lt_of_descends hψ down (by omega), zpow_lt_of_descends hψ down pos⟩
    · have lt {m n : ℤ} (h : m < n) : (ψ ^ m) p < (ψ ^ n) p := by
        simpa using zpow_lt_of_descends (strictMono_inv hψ) (inv_descends hψ up) (neg_lt_neg h)
      exact .inr ⟨up, lt pos, lt (by omega)⟩
  have dx := direction ⟨_, _, tile⟩
  have dy := direction ⟨_, _, t.rotate tile⟩
  by_cases ay : a ∈ basin ψ y
  · have ax := notMem_basin hψ yx ay
    have ends : (ψ ^ (j + 1)) y ≤ a ∧ a < (ψ ^ j) y :=
      ⟨le_of_not_gt fun lt => passed (.inr ((basin_ccw_iff ay (orbit y _) (notMem_basin hψ xy (orbit x _))).2 lt)),
        (basin_ccw_iff ay (orbit y j) (notMem_basin hψ xy (orbit x j))).1
          (median.fst.resolve_left fun e => ax (e ▸ orbit x j))⟩
    obtain ⟨down, -, lt⟩ := dy.resolve_right fun h => h.2.2.not_gt (ends.1.trans_lt ends.2)
    have inside := (basin_ccw_iff ay mem_basin_self xy).2 (ends.2.trans lt)
    have hc : x ≤ c ∧ c < (ψ ^ j) x := by
      by_picture [inside, hzj y mem_basin_self x mem_basin_self, basin_side mem_basin_self (orbit x j) hzj.notMem_right,
        median.trd, t.not_linked tile (t.rotate (t.rotate median.tile))]
    exact ⟨⟨(dx.resolve_left fun h => h.2.2.not_gt (hc.1.trans_lt hc.2)).1, down⟩, .inl ⟨ends.1, ends.2.le, c,
      basin_convex mem_basin_self (orbit x j) hc.1 hc.2.le, _, .inl (t.rotate (t.rotate median.tile))⟩⟩
  by_cases ax : a ∈ basin ψ x
  · have ends : (ψ ^ j) x ≤ a ∧ a < (ψ ^ (j + 1)) x :=
      ⟨by by_picture [basin_side ax (orbit x j) (notMem_basin hψ yx (orbit y j)), median.fst],
        by by_picture [basin_side ax (orbit x (j + 1)) (notMem_basin hψ yx (orbit y (j + 1))), passed]⟩
    obtain ⟨up, lt, -⟩ := dx.resolve_left fun h => h.2.1.not_gt (ends.1.trans_lt ends.2)
    have inside := (basin_ccw_iff mem_basin_self ax yx).2 (lt.trans_le ends.1)
    have hb : (ψ ^ j) y ≤ b ∧ b ≤ y := by
      by_picture [inside, hzj y mem_basin_self x mem_basin_self, basin_side mem_basin_self (orbit y j) hzj.notMem_left,
        median.snd, t.not_linked tile median.tile]
    exact ⟨⟨up, (dy.resolve_right fun h => h.2.1.not_ge (hb.1.trans hb.2)).1⟩, .inr ⟨ends.1, ends.2.le, b,
      basin_convex (orbit y j) mem_basin_self hb.1 hb.2, _, .inr median.tile⟩⟩
  refine absurd ?_ passed
  by_picture [median.fst, basin_side (orbit x j) (orbit x (j + 1)) ax,
    basin_side (orbit x j) (orbit x (j + 1)) (notMem_basin hψ yx (orbit y j)),
    basin_side (orbit y j) (orbit y (j + 1)) ay,
    basin_side (orbit y j) (orbit y (j + 1)) (notMem_basin hψ xy (orbit x (j + 1)))]

include normal

/-- The corner of the median between `x` and `y` is overtaken at most `6 (K + 1)` times. -/
theorem card_overtaken_le (tile : Tile x y z) (xy : Distant Tile ψ x y) (yz : Distant Tile ψ y z)
    (zx : Distant Tile ψ z x) {E : Finset ℕ}
    (pos : ∀ j ∈ E, 0 < j) (h : ∀ j ∈ E, ∃ a b c, IsMedian Tile ((ψ ^ j) x) ((ψ ^ j) y) ((ψ ^ j) z) a b c ∧
      ¬ OnArc ((ψ ^ (j + 1)) x) ((ψ ^ (j + 1)) y) a) : E.card ≤ 6 * (K + 1) := by
  classical
  have hz := between_of_ccw hψ (t.ccw tile).rotate (mt (basin_symm hψ) xy.notMem)
    (mt (basin_symm hψ) yz.notMem) zx.notMem
  have : Nonempty α := ⟨x⟩
  choose! a b c median passed using h
  have reason (j) (hj : j ∈ E) := overtaken t hψ moves tile xy.notMem hz (j := j) (by exact_mod_cast pos j hj)
    (by exact_mod_cast median j hj : IsMedian Tile _ _ _ (a j) (b j) (c j)) (by exact_mod_cast passed j hj)
  obtain rfl | ⟨j, hj⟩ := E.eq_empty_or_nonempty
  · simp
  have s := isStrip t hψ moves normal tile xy hz (reason j hj).1.1 (reason j hj).1.2
  let Right (j : ℕ) := (ψ ^ (j + 1 : ℤ)) y ≤ a j ∧ a j ≤ (ψ ^ (j : ℤ)) y ∧ ∃ p ∈ basin ψ x, Leaf Tile p (a j)
  have right := s.card_le t (E := (E.filter Right).image fun j : ℕ => (j : ℤ))
    (Finset.forall_mem_image.2 fun j hj => ⟨a j, (Finset.mem_filter.1 hj).2⟩)
  have left := s.flip.card_le t (E := (E.filter (¬ Right ·)).image fun j : ℕ => -(j + 1 : ℤ))
    (Finset.forall_mem_image.2 fun j hj => ⟨a j, by
      rw [inv_zpow', inv_zpow', basin_inv, neg_neg, show -(-(j + 1 : ℤ) + 1) = j by omega]
      exact (reason j (Finset.mem_filter.1 hj).1).2.resolve_left (Finset.mem_filter.1 hj).2⟩)
  rw [Finset.card_image_of_injective _ fun i j h => by simpa using h] at right left
  have := Finset.card_filter_add_card_filter_not (s := E) Right
  omega

/-- In some early step, none of the three corners of the median is overtaken. -/
theorem exists_settles_of_distant (tile : Tile x y z) (xy : Distant Tile ψ x y) (yz : Distant Tile ψ y z)
    (zx : Distant Tile ψ z x) : ∃ j ∈ Finset.Ioc 0 (18 * (K + 1) + 1), Settles Tile ψ j := by
  classical
  choose a b c median using fun j : ℕ =>
    t.exists_median (show Ccw ((ψ ^ j) x) ((ψ ^ j) y) ((ψ ^ j) z) from preservesOrder_zpow hψ j (t.ccw tile))
  let passed (x y : α) (a : ℕ → α) :=
    (Finset.Ioc 0 (18 * (K + 1) + 1)).filter fun j => ¬ OnArc ((ψ ^ (j + 1)) x) ((ψ ^ (j + 1)) y) (a j)
  have pos {x y : α} {a : ℕ → α} {j : ℕ} (h : j ∈ passed x y a) : 0 < j :=
    (Finset.mem_Ioc.1 (Finset.mem_filter.1 h).1).1
  have h₁ := card_overtaken_le t hψ moves normal tile xy yz zx (E := passed x y a) (fun _ => pos)
    fun j hj => ⟨_, _, _, median j, (Finset.mem_filter.1 hj).2⟩
  have h₂ := card_overtaken_le t hψ moves normal (t.rotate tile) yz zx xy (E := passed y z b) (fun _ => pos)
    fun j hj => ⟨_, _, _, t.rotate_median (median j), (Finset.mem_filter.1 hj).2⟩
  have h₃ := card_overtaken_le t hψ moves normal (t.rotate (t.rotate tile)) zx xy yz (E := passed z x c) (fun _ => pos)
    fun j hj => ⟨_, _, _, t.rotate_median (t.rotate_median (median j)), (Finset.mem_filter.1 hj).2⟩
  have h₄ := Finset.card_union_le (passed x y a) (passed y z b ∪ passed z x c)
  have h₅ := Finset.card_union_le (passed y z b) (passed z x c)
  obtain ⟨j, hj, quiet⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := passed x y a ∪ (passed y z b ∪ passed z x c))
    (t := Finset.Ioc 0 (18 * (K + 1) + 1)) (by rw [Nat.card_Ioc]; omega)
  simp only [passed, Finset.mem_union, Finset.mem_filter, hj, true_and, not_or, not_not] at quiet
  exact ⟨j, hj, x, y, z, _, _, _, tile, median j, (median j).tile, quiet.1, quiet.2.1, quiet.2.2⟩

end Increasing

/-- **The median settles.** Let a principal map normalize the deck group and fix no corner. Then two consecutive images
of some tile have the same median, after a number of steps that is linear in the number of orbits of tiles. -/
theorem IsPrincipal.exists_settles (principal : IsPrincipal ψ) (t : IsTiling G Tile K) (hψ : PreservesOrder ψ)
    (moves : ∀ z, Corner Tile z → ψ z ≠ z) (normal : ∀ γ ∈ G, ∀ n : ℤ, ψ ^ n * γ * (ψ ^ n)⁻¹ ∈ G) :
    ∃ j ∈ Finset.Ioc 0 (18 * (K + 1) + 1), Settles Tile ψ j := by
  obtain ⟨a, a', b, b', c, c', order, ta, tb, tc⟩ := principal
  -- Put a corner into each trap, and one between every two traps.
  have trapped {a a' u v : α} (h : Traps ψ a a') (sub : ∀ z, Ccw a z a' → Ccw u z v) :
      ∃ x, Corner Tile x ∧ ∀ n : ℕ, Ccw u ((ψ ^ n) x) v :=
    let ⟨_, _, ne, stays⟩ := h
    (t.dense ne).imp fun x hx => ⟨hx.1, fun n => sub _ (stays x hx.2 n)⟩
  obtain ⟨u, hu, cu⟩ := t.dense order.2.2.2.ne₂₃
  obtain ⟨v, hv, av⟩ := t.dense order.2.1.ne₂₃
  obtain ⟨w, hw, bw⟩ := t.dense order.2.2.1.ne₂₃
  have cu' : Ccw c u a := by by_picture [order.2.2.2, cu]
  have av' : Ccw a v b := by by_picture [order.2.1, av]
  have bw' : Ccw b w c := by by_picture [order.2.2.1, bw]
  have uvw : Ccw u v w := by by_picture [order.1, cu', av', bw']
  obtain ⟨x, hx, sx⟩ := trapped (u := u) (v := v) ta fun z h => by by_picture [order.1, cu', order.2.1, av, h]
  obtain ⟨y, hy, sy⟩ := trapped (u := v) (v := w) tb fun z h => by by_picture [order.1, av', order.2.2.1, bw, h]
  obtain ⟨z, hz, sz⟩ := trapped (u := w) (v := u) tc fun z h => by by_picture [order.1, bw', order.2.2.2, cu, h]
  -- Open the circle so that `ψ` is increasing. Everything else refers to the cyclic order only.
  have reopen := @t.reopen
  obtain ⟨o, same, mono⟩ := exists_linearOrder (z' := y) hψ sx fun n => by by_picture [uvw, sy n]
  have t' := reopen same
  rw [← same] at uvw sx sy sz
  obtain ⟨x, y, z, tile, xy, yz, zx⟩ := exists_distant t' mono moves uvw hu hv hw ⟨hx, .of_forall sx⟩
    ⟨hy, .of_forall sy⟩ ⟨hz, .of_forall sz⟩
  obtain ⟨j, le, x, y, z, a, b, c, tile, ⟨h₀, h₁, h₂, h₃⟩, -, h₄, h₅, h₆⟩ :=
    exists_settles_of_distant t' mono moves normal tile xy yz zx
  simp only [OnArc, same] at h₁ h₂ h₃ h₄ h₅ h₆
  clear t' xy yz zx mono uvw sx sy sz same o
  exact ⟨j, le, x, y, z, a, b, c, tile, ⟨h₀, h₁, h₂, h₃⟩, h₀, h₄, h₅, h₆⟩

end MappingClasses.Singular
