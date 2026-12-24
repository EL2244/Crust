import MappingClasses.Closed.Singular.Basins
import MappingClasses.Closed.Singular.Tiling

/-!
# The leaves through a singular point have few slopes

The proofs use only the cyclic order, but here is the picture. The lift `ψ` fixes a singular point `σ` of a flat metric,
and its basins are the quadrants between the prongs. A leaf of the tiling that joins two distant quadrants passes
through `σ`, and the position of its end in a basin, counted in periods of `ψ`, is the logarithm of its slope there. The
paper shows that saddle connections of very different slopes cross (Lemma 8.8), by the bound of Gadre and Tsai. We need
only that few slopes occur (`IsStrip.card_le`), and this follows from the pigeonhole principle.

The leaves that join two given basins form a *strip*, and between them lie thin tiles, the *spikes*. If two spikes are
translates of each other, then one of them goes on through a translate of `σ`. So it is *hidden*: it ends behind a
stable leaf of that point. A stable leaf does not cross its image, so the stable leaves cannot hide a whole period.
Hence every period has a spike that is *exposed*, or not hidden, and these spikes lie in different orbits.

Stable leaves are represented by the leaves of the tiling, moved back by a large power of `ψ`. We draw the strip as a
stack of horizontal leaves, with the ascending basin on the left and the descending one on the right. Since the circle
runs counterclockwise, `ψ` moves both ends of a leaf towards the bottom.
-/

noncomputable section

namespace MappingClasses.Singular

open Equiv Filter

variable {α : Type*} [LinearOrder α] {G : Subgroup (Perm α)} {Tile : α → α → α → Prop} {K N N' : ℕ} {γ ψ : Perm α}
  {p q q' w w' x y : α}

/-! ## Hidden intervals -/

/-- The interval from `q` to `w` lies behind a stable leaf that spans at most `N` periods. -/
def Hidden (Tile : α → α → α → Prop) (ψ : Perm α) (N : ℕ) (q w : α) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∃ u v, Leaf Tile ((ψ ^ k) u) ((ψ ^ k) v) ∧ u < q ∧ w < v ∧ ∃ n ≤ N, (ψ ^ n) v ≤ u

theorem Hidden.mono (h : Hidden Tile ψ N q w) (hN : N ≤ N') (hq : q ≤ q') (hw : w' ≤ w) : Hidden Tile ψ N' q' w' :=
  Eventually.mono h fun _ ⟨u, v, leaf, hu, hv, n, le, narrow⟩ =>
    ⟨u, v, leaf, hu.trans_le hq, hw.trans_lt hv, n, le.trans hN, narrow⟩

/-- Stable leaves do not cross, so of two that overlap, one hides the other. -/
theorem Hidden.union (t : IsTiling G Tile K) (hψ : StrictMono ψ) (h : Hidden Tile ψ N q w) (h' : Hidden Tile ψ N q' w')
    (le : q' ≤ w) : Hidden Tile ψ N q w' := by
  refine (Eventually.and h h').mono fun k ⟨⟨u, v, leaf, hu, hv, narrow⟩, u', v', leaf', hu', hv', narrow'⟩ => ?_
  have unlinked := t.unlinked leaf leaf'
  simp only [Linked, ccw_def, (strictMono_pow hψ k).lt_iff_lt] at unlinked
  obtain le | le : v' ≤ v ∨ u' ≤ u := by by_picture [hu'.trans (le.trans_lt hv), unlinked]
  exacts [⟨u, v, leaf, hu, hv'.trans_le le, narrow⟩, ⟨u', v', leaf', le.trans_lt hu, hv', narrow'⟩]

theorem Hidden.apply (hψ : StrictMono ψ) (h : Hidden Tile ψ N q w) : Hidden Tile ψ N (ψ q) (ψ w) := by
  filter_upwards [(tendsto_add_atTop_nat 1).eventually h] with k ⟨u, v, leaf, hu, hv, n, le, narrow⟩
  refine ⟨ψ u, ψ v, by rwa [pow_succ] at leaf, hψ hu, hψ hv, n, le, ?_⟩
  rw [← Perm.mul_apply, ← pow_succ, pow_succ']
  exact hψ.monotone narrow

/-- A whole period is never hidden. -/
theorem not_hidden_period (t : IsTiling G Tile K) (hψ : StrictMono ψ) (down : ψ y < y) :
    ¬ Hidden Tile ψ N (ψ y) y := fun h => by
  have long (n : ℕ) : Hidden Tile ψ N ((ψ ^ n) y) y := by
    induction n with
    | zero => exact h.mono le_rfl down.le le_rfl
    | succ n ih => rw [pow_succ']; exact (ih.apply hψ).union t hψ h le_rfl
  obtain ⟨-, u, v, -, hu, hv, n, le, narrow⟩ := Eventually.exists (long N)
  have : (ψ ^ N) y ≤ (ψ ^ n) y := by simpa using zpow_le_of_descends hψ down (m := n) (n := N) (by omega)
  exact (hu.trans (this.trans_lt (strictMono_pow hψ n hv))).not_ge narrow

/-! ## Spikes -/

/-- The basin of `x` ascends, that of `y` descends, and a strip of tiles joins them. At the top and at the bottom of the
strip lies a tile whose third corner is in neither basin. -/
structure IsStrip (G : Subgroup (Perm α)) (Tile : α → α → α → Prop) (ψ : Perm α) (x y : α) : Prop where
  mono : StrictMono ψ
  normal : ∀ γ ∈ G, ∀ n : ℤ, ψ ^ n * γ * (ψ ^ n)⁻¹ ∈ G
  up : x < ψ x
  down : ψ y < y
  top : ∃ p ∈ basin ψ x, ∃ q ∈ basin ψ y, ∃ a, Between ψ y x a ∧ Tile p q a
  bottom : ∃ q ∈ basin ψ y, ∃ p ∈ basin ψ x, ∃ b, Between ψ x y b ∧ Tile q p b

/-- A tile with its tip `p` in the basin of `x`, and its wide end, from `q` to `w`, in that of `y`. -/
structure IsSpike (Tile : α → α → α → Prop) (ψ : Perm α) (x y p q w : α) : Prop where
  tile : Tile p q w
  tip : p ∈ basin ψ x
  low : q ∈ basin ψ y
  high : w ∈ basin ψ y

/-- No neighbourhood of the interval from `q` to `w` is hidden. -/
def Exposed (Tile : α → α → α → Prop) (ψ : Perm α) (q w : α) : Prop := ∀ N w', w < w' → ¬ Hidden Tile ψ N q w'

namespace IsStrip

variable (t : IsTiling G Tile K) (s : IsStrip G Tile ψ x y)
include s

/-- The same strip, upside down and with time reversed. -/
theorem flip : IsStrip G Tile ψ⁻¹ y x where
  mono := strictMono_inv s.mono
  normal γ hγ n := by simpa only [inv_zpow'] using s.normal γ hγ (-n)
  up := inv_ascends s.mono s.down
  down := inv_descends s.mono s.up
  top := by simpa only [Between, basin_inv] using s.bottom
  bottom := by simpa only [Between, basin_inv] using s.top

theorem notMem (hp : p ∈ basin ψ x) : p ∉ basin ψ y :=
  notMem_basin s.mono (fun h => (descends_of_mem s.mono s.down h).not_gt s.up) hp

theorem ccw_right (hp : p ∈ basin ψ x) (hq : q ∈ basin ψ y) (hw : w ∈ basin ψ y) (lt : q < w) : Ccw p q w :=
  (basin_ccw_iff hq hw (s.notMem hp)).2 lt

theorem ccw_left {p' : α} (hq : q ∈ basin ψ y) (hp : p ∈ basin ψ x) (hp' : p' ∈ basin ψ x) (lt : p < p') : Ccw q p p' :=
  (basin_ccw_iff hp hp' fun h => s.notMem h hq).2 lt

include t

/-- Let `γ` take one spike to another, and move `σ` towards their wide ends. Then the second spike is hidden behind a
stable leaf of `γ σ`. The direction is read off from two points `x₁`, `y₁` near the bottom of the strip. -/
theorem not_exposed (hγ : γ ∈ G) (h : IsSpike Tile ψ x y p q w) (h' : IsSpike Tile ψ x y (γ p) (γ q) (γ w)) {x₁ y₁ : α}
    (hx₁ : x₁ ∈ basin ψ x) (hy₁ : y₁ ∈ basin ψ y) (lt : p < x₁) (right : ¬ Ccw (γ p) (γ x₁) y₁) :
    ¬ Exposed Tile ψ (γ q) (γ w) := by
  have keeps := t.preservesOrder γ hγ
  obtain ⟨y₀, hy₀, x₀, hx₀, b₀, hb₀, tile⟩ := s.bottom
  -- Move the bottom tile backwards. Its corners `X k` and `Y k` climb to the top of the strip.
  let X (k : ℕ) := (ψ⁻¹ ^ k) x₀
  let Y (k : ℕ) := (ψ⁻¹ ^ k) y₀
  let B (k : ℕ) := (ψ⁻¹ ^ k) b₀
  have hX (k : ℕ) : X k ∈ basin ψ x := by simpa [X] using zpow_mem_basin s.mono hx₀ (-k)
  have hY (k : ℕ) : Y k ∈ basin ψ y := by simpa [Y] using zpow_mem_basin s.mono hy₀ (-k)
  have hB (k : ℕ) : Between ψ x y (B k) := by simpa [B] using between_zpow s.mono hb₀ (-k)
  have climbs {z : α} (hz : z ∈ basin ψ y) : ∀ᶠ k in atTop, z < Y k :=
    eventually_gt s.flip.mono s.flip.up (by rwa [basin_inv]) (by rwa [basin_inv])
  have moved (k : ℕ) : Tile ((ψ ^ k) (γ (Y k))) ((ψ ^ k) (γ (X k))) ((ψ ^ k) (γ (B k))) := by
    simpa [X, Y, B] using t.map (s.normal γ hγ k) tile
  have first (k : ℕ) : Ccw (γ p) (γ x₁) (γ (B k)) := keeps ((basin_ccw_iff h.tip hx₁ (hB k).notMem_left).2 lt).rotate
  have second (k : ℕ) : Ccw (γ p) (γ (B k)) (γ q) := keeps (hB k p h.tip q h.low)
  -- The translate of such a tile lies to its right. So `γ` maps most of the circle between `y₁` and `Y j`.
  have climbs' : ∀ᶠ k in atTop, X k < p :=
    eventually_lt s.flip.mono s.flip.down (by rwa [basin_inv]) (by rw [basin_inv]; exact h.tip)
  obtain ⟨j, last, above, above', above''⟩ :=
    (climbs'.and ((climbs h'.low).and ((climbs h.high).and (climbs hy₁)))).exists
  have left : ¬ Ccw (γ p) (Y j) (γ (X j)) := by
    have unlinked : ¬ Linked (B j) (Y j) (γ (X j)) (γ (B j)) := fun l =>
      t.not_linked (t.rotate (t.rotate tile)) (t.rotate (moved j))
        (by simpa [Y, B] using (preservesOrder_zpow s.mono j).linked l)
    have : Ccw (γ p) (B j) (γ (B j)) := by by_picture [hB j _ h'.tip _ hy₁, right, first j]
    by_picture [this, (second j).trans (s.ccw_right h'.tip h'.low (hY j) above), unlinked]
  have inside {u v : α} (h₁ : Ccw (γ p) (γ x₁) u) (h₂ : Ccw (γ p) u (γ v)) (hv : v ∈ basin ψ y) :
      y₁ < u ∧ u < γ v ∧ γ v < Y j := by
    have low : Ccw (γ p) y₁ u := by by_picture [right, h₁, s.ccw_right h'.tip hy₁ (hY j) above'']
    have : Ccw (γ p) (γ v) (Y j) := by
      by_picture [keeps (s.ccw_left hv (hX j) h.tip last).rotate.rotate, left,
        (s.ccw_right h'.tip hy₁ (hY j) above'').ne₁₃]
    by_picture [above'', low, h₂, this]
  -- Hence the leaves from `γ (B k)` to `γ (Y k)` span boundedly many periods, and they hide the second spike.
  have start := (first 0).trans (second 0)
  obtain ⟨N, hN⟩ := (eventually_lt s.mono s.down (hY j) hy₁).exists
  have room := keeps (s.ccw_right h.tip h.high (hY j) above')
  refine fun exposed => exposed N (γ (Y j)) (inside (start.trans (t.ccw h'.tile)) room (hY j)).2.1 ?_
  refine (climbs (hY j)).mono fun k hk => ?_
  have low := inside (first k) (second k) h.low
  have high := inside ((start.trans (t.ccw h'.tile)).trans room) (keeps (s.ccw_right h.tip (hY j) (hY k) hk)) (hY k)
  exact ⟨γ (B k), γ (Y k), ⟨_, .inl (t.rotate (t.rotate (moved k)))⟩, low.2.1, high.2.1, N, le_rfl,
    (((strictMono_pow s.mono N high.2.2).trans hN).trans low.1).le⟩

/-- Each orbit of tiles has at most one exposed spike. -/
theorem eq_one_of_exposed (hγ : γ ∈ G) (h : IsSpike Tile ψ x y p q w) (h' : IsSpike Tile ψ x y (γ p) (γ q) (γ w))
    (e : Exposed Tile ψ q w) (e' : Exposed Tile ψ (γ q) (γ w)) : γ = 1 := by
  have keeps := t.preservesOrder γ hγ
  obtain ⟨x₀, hx₀, y₀, hy₀, a, ha, tile⟩ := s.top
  -- Move the top tile forwards until it crosses both spikes.
  obtain ⟨n, ⟨hp, hp'⟩, hq, hq'⟩ :=
    (((eventually_gt s.mono s.up hx₀ h.tip).and (eventually_gt s.mono s.up hx₀ h'.tip)).and
    ((eventually_lt s.mono s.down hy₀ h.low).and (eventually_lt s.mono s.down hy₀ h'.low))).exists
  have hX := pow_mem_basin s.mono hx₀ n
  have hY := pow_mem_basin s.mono hy₀ n
  have hA : Between ψ y x ((ψ ^ n) a) := by simpa using between_zpow s.mono ha n
  have mem : (ψ ^ n)⁻¹ * γ * ψ ^ n ∈ G := by simpa using s.normal γ hγ (-n)
  have unlinked {a b c a' b' c' : α} (h : Tile a b c) (h' : Tile a' b' c') :
      ¬ Linked ((ψ ^ n) a) ((ψ ^ n) b) (γ ((ψ ^ n) a')) (γ ((ψ ^ n) b')) := fun l =>
    t.not_linked h (t.map mem h') (by simpa using (preservesOrder_zpow s.mono (-n)).linked l)
  -- Its translate crosses the second spike too, and lies neither to its right nor to its left.
  have h₁ : Ccw (γ p) (γ ((ψ ^ n) x₀)) ((ψ ^ n) y₀) := by_contra fun right => s.not_exposed t hγ h h' hX hY hp right e'
  have h₂ : Ccw (γ p) ((ψ ^ n) x₀) (γ ((ψ ^ n) y₀)) := by_contra fun left =>
    s.not_exposed t (G.inv_mem hγ) h' (by simpa using h) hX hY hp' (fun c => left (by simpa using keeps c))
      (by simpa using e)
  -- Since the moved tile and its translate do not cross, they have two corners in common.
  have c₁ := (s.ccw_left hY h'.tip hX hp').rotate
  have c₂ := keeps (s.ccw_left hY h.tip hX hp).rotate
  have c₃ := s.ccw_right h'.tip hY h'.low hq'
  have c₄ := keeps (s.ccw_right h.tip hY h.low hq)
  have c₅ := (hA _ h'.low _ h'.tip).rotate.rotate
  have c₆ := keeps (hA _ h.low _ h.tip).rotate.rotate
  have ex : γ ((ψ ^ n) x₀) = (ψ ^ n) x₀ := by
    have : ¬ Ccw (γ p) ((ψ ^ n) x₀) (γ ((ψ ^ n) x₀)) := by
      by_picture [h₁, c₃.trans c₆, unlinked tile (t.rotate (t.rotate tile))]
    by_picture [h₂, c₂, this, c₄.trans c₅, unlinked (t.rotate (t.rotate tile)) tile]
  have ey : γ ((ψ ^ n) y₀) = (ψ ^ n) y₀ := by
    have : ¬ Ccw (γ p) (γ ((ψ ^ n) y₀)) ((ψ ^ n) y₀) := by by_picture [h₂, c₃.trans c₆, unlinked tile (t.rotate tile)]
    by_picture [h₁, c₂, this, c₄.trans c₅, unlinked (t.rotate tile) tile]
  have := t.free mem tile (by simp [ex]) (by simp [ey])
  rwa [mul_assoc, inv_mul_eq_one, eq_comm, mul_eq_right] at this

/-- Between two leaves of the strip that end more than a period apart, there is an exposed spike. -/
theorem exists_exposed {p₁ w₁ p₂ w₂ : α} (low : Leaf Tile p₁ w₁) (high : Leaf Tile p₂ w₂) (hp₁ : p₁ ∈ basin ψ x)
    (hp₂ : p₂ ∈ basin ψ x) (hw₁ : w₁ ∈ basin ψ y) (hw₂ : w₂ ∈ basin ψ y) (far : w₁ < ψ w₂) :
    ∃ p q w, IsSpike Tile ψ x y p q w ∧ Exposed Tile ψ q w ∧ w₁ < w ∧ w ≤ w₂ := by
  have down := descends_of_mem s.mono s.down hw₂
  have lt := far.trans down
  have dense {a b : α} (h : a < b) : ∃ z, a < z ∧ z < b := (t.dense h.ne).imp fun z hz => by by_picture [h, hz.2]
  -- Cut where the hidden interval around `ψ w₂` ends.
  let L := {z | z < ψ w₂ ∨ ¬ Exposed Tile ψ (ψ w₂) z}
  have lower (a) (ha : a ∈ L) (b) (hb : b ∉ L) : a < b :=
    lt_of_not_ge fun le => hb (ha.imp le.trans_lt (mt fun e N z lt => e N z (le.trans_lt lt)))
  have more (a) (ha : a ∈ L) : ∃ b ∈ L, a < b := by
    obtain ha | ha := ha
    · exact (dense ha).imp fun b hb => ⟨.inl hb.2, hb.1⟩
    · exact by_contra fun none => ha fun N z lt hidden =>
        none ((dense lt).imp fun b hb => ⟨.inr fun e => e N z hb.2 hidden, hb.1⟩)
  obtain ⟨p, q, w, tile, hp, le, hq, hw, le'⟩ := t.exists_straddling low high (s.ccw_right hp₁ hw₁ hw₂ lt)
    (s.ccw_right hp₂ hw₁ hw₂ lt) lower more (.inl far) fun h => h.elim down.not_gt fun h =>
      h fun N z lt hidden => not_hidden_period t s.mono down (hidden.mono le_rfl le_rfl lt.le)
  have qw := lower q hq w hw
  have tip : p₂ ≤ p ∧ p ≤ p₁ := by
    by_picture [basin_side hp₁ hp₂ fun h => s.notMem h hw₁, basin_side hp₁ hp₂ fun h => s.notMem h hw₂,
      s.ccw_right hp₁ hw₁ hw₂ lt, t.unlinked low high, hp]
  refine ⟨p, q, w, ⟨tile, basin_convex hp₂ hp₁ tip.1 tip.2, basin_convex hw₁ hw₂ le (qw.le.trans le'),
    basin_convex hw₁ hw₂ (le.trans qw.le) le'⟩, fun N z lt hidden => hw (.inr fun e => ?_), le.trans_lt qw, le'⟩
  obtain hq | hq := hq
  · exact e N z lt (hidden.mono le_rfl hq.le le_rfl)
  · exact hq fun N' z' lt' hidden' => e (N' + N) z lt
      ((hidden'.mono (by omega) le_rfl le_rfl).union t s.mono (hidden.mono (by omega) le_rfl le_rfl) lt'.le)

/-- **Few slopes.** The leaves of the strip end in at most `3 (K + 1)` periods of the basin of `y`. -/
theorem card_le {E : Finset ℤ}
    (h : ∀ j ∈ E, ∃ w, (ψ ^ (j + 1)) y ≤ w ∧ w ≤ (ψ ^ j) y ∧ ∃ p ∈ basin ψ x, Leaf Tile p w) :
    E.card ≤ 3 * (K + 1) := by
  classical
  have : Nonempty α := ⟨x⟩
  choose! e low high p hp leaf using h
  obtain ⟨F, few, all⟩ := t.few
  -- The orbits whose exposed spike lies below the leaf number `j`.
  let below (j : ℤ) := F.filter fun r =>
    ∃ p q w, IsSpike Tile ψ x y p q w ∧ Exposed Tile ψ q w ∧ w ≤ e j ∧ ∃ γ ∈ G, (γ p, γ q, γ w) = r
  have bound (j : ℤ) : (below j).card ≤ K := (Finset.card_filter_le ..).trans few
  have drops (j) (hj : j ∈ E) (k) (hk : k ∈ E) (far : j + 3 ≤ k) : (below k).card < (below j).card := by
    have mem (j) (hj : j ∈ E) : e j ∈ basin ψ y := ⟨_, _, low j hj, high j hj⟩
    have : (ψ ^ (1 + (j + 1))) y ≤ ψ (e j) := by rw [zpow_one_add]; exact s.mono.monotone (low j hj)
    obtain ⟨a, b, c, spike, exposed, lt, le⟩ := s.exists_exposed t (leaf k hk) (leaf j hj) (hp k hk) (hp j hj)
      (mem k hk) (mem j hj)
      (((high k hk).trans_lt (zpow_lt_of_descends s.mono s.down (by omega))).trans_le this)
    obtain ⟨γ, hγ, listed⟩ := all a b c spike.tile
    refine Finset.card_lt_card ⟨fun r hr => ?_, fun sub => ?_⟩
    · obtain ⟨hr, a, b, c, h₁, h₂, h₃, h₄⟩ := Finset.mem_filter.1 hr
      exact Finset.mem_filter.2 ⟨hr, a, b, c, h₁, h₂, h₃.trans (lt.le.trans le), h₄⟩
    obtain ⟨-, a', b', c', spike', exposed', le', δ, hδ, eq⟩ :=
      Finset.mem_filter.1 (sub (Finset.mem_filter.2 ⟨listed, a, b, c, spike, exposed, le, γ, hγ, rfl⟩))
    obtain ⟨rfl, rfl, rfl⟩ : a' = (δ⁻¹ * γ) a ∧ b' = (δ⁻¹ * γ) b ∧ c' = (δ⁻¹ * γ) c := by
      simp only [Prod.mk.injEq] at eq
      simp [← eq.1, ← eq.2.1, ← eq.2.2]
    rw [s.eq_one_of_exposed t (G.mul_mem (G.inv_mem hδ) hγ) spike spike' exposed exposed'] at le'
    exact lt.not_ge le'
  -- So `j` is determined by the number of these orbits and by its residue modulo 3.
  rw [← Finset.card_range (3 * (K + 1))]
  refine Finset.card_le_card_of_injOn (fun j => 3 * (below j).card + (j % 3).toNat) (fun j _ => ?_)
    fun j hj k hk eq => ?_
  · have := bound j
    simp only [Finset.mem_coe, Finset.mem_range]
    omega
  · have := drops j hj k hk
    have := drops k hk j hj
    simp only at eq
    omega

end IsStrip

end MappingClasses.Singular
