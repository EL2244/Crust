import MappingClasses.Closed.Singular.Thurston.CommonEnd

/-!
# From an invariant lamination to six fixed points

We follow Casson and Bleiler. A lamination has complementary regions, its *gaps*. We describe a side of a gap by a leaf
and a point that is visible from its ends. The sides fall into few orbits, because the median tile of these three points
determines the leaf. So a small power of a class that preserves the lamination has a lift that fixes a side. The lift
then fixes the next two sides of the gap as well, and a point beyond each of the three.

In this file a *leaf* is a leaf of the closure of the lamination (`Limit`), and not of the tiling.
-/

noncomputable section

namespace MappingClasses.Singular

open Equiv Filter

variable {ι β : Type*} [LinearOrder β] {G H : Subgroup (Perm β)} {Tile : β → β → β → Prop} {K : ℕ} {L : β → β → Prop}
  {g φ ψ : Perm β} {a a' b b' c p q r u v w x y z : β}

/-- The chord from `a` to `b` crosses no chord of `L`. -/
def Misses (L : β → β → Prop) (a b : β) : Prop := ∀ u v, L u v → ¬ Linked a b u v

/-- The chord crosses nothing that misses `L`. For a lamination, these chords are the limits of leaves. -/
abbrev Limit (L : β → β → Prop) : β → β → Prop := Misses (Misses L)

theorem Misses.symm (h : Misses L a b) : Misses L b a := fun u v l c => h u v l c.swap_left

theorem limit_of_mem (h : L a b) : Limit L a b := fun _ _ free c => free a b h c.symm

/-- The chords in `L` do not cross, and `H` permutes them. -/
structure IsLamination (H : Subgroup (Perm β)) (L : β → β → Prop) : Prop where
  preservesOrder : ∀ g ∈ H, PreservesOrder g
  misses : ∀ {a b}, L a b → Misses L a b
  map : ∀ {g a b}, g ∈ H → L a b → L (g a) (g b)

/-- From one end of the chord one can see the point `z`, which lies on its right. -/
def Visible (L : β → β → Prop) (a a' z : β) : Prop := Ccw a z a' ∧ (Misses L a z ∨ Misses L z a')

namespace IsLamination

variable (l : IsLamination H L)
include l

theorem map_misses (hg : g ∈ H) (h : Misses L a b) : Misses L (g a) (g b) := fun _ _ leaf c =>
  h _ _ (l.map (H.inv_mem hg) leaf) (by simpa using (l.preservesOrder g hg).inv.linked c)

theorem map_limit (hg : g ∈ H) (h : Limit L a b) : Limit L (g a) (g b) := fun _ _ free c =>
  h _ _ (l.map_misses (H.inv_mem hg) free) (by simpa using (l.preservesOrder g hg).inv.linked c)

theorem misses_iff (hg : g ∈ H) : Misses L (g a) (g b) ↔ Misses L a b :=
  ⟨fun h => by simpa using l.map_misses (H.inv_mem hg) h, l.map_misses hg⟩

theorem misses_of_limit (h : Limit L a b) : Misses L a b := fun u v leaf => h u v (l.misses leaf)

end IsLamination

/-- Take two leaves, each with a point that is visible from its first end. If the two triples have the same median, then
these ends are equal. The same holds for the second ends. -/
theorem ends_eq (side : Limit L a a') (side' : Limit L b b') (o : Ccw a z a') (o' : Ccw b w b')
    (h : IsMedian Tile a z a' p q r) (h' : IsMedian Tile b w b' p q r) :
    (Misses L a z → Misses L b w → a = b) ∧ (Misses L z a' → Misses L w b' → a' = b') := by
  constructor <;> intro free free' <;>
    by_picture [o, h.ccw h' o o', h'.ccw h o' o, side _ _ free', side' _ _ free]

variable [CompactCircle β]

theorem misses_of_converges {F : Filter ι} [F.NeBot] {u v : ι → β} (hu : Converges F u a) (hv : Converges F v b)
    (h : ∀ᶠ i in F, Misses L (u i) (v i)) : Misses L a b := fun x y leaf c =>
  (h.and (hu.linked hv converges_const converges_const c)).exists.elim fun _ h => h.1 x y leaf h.2

/-- The leaves that lie within the arc from `p` to `q` and cut off `x` converge outwards to a leaf from `a` to `b`. -/
theorem exists_outermost (l : IsLamination H L) (o : Ccw p x q) (some : ∃ u v, Limit L u v ∧ Ccw p u x ∧ Ccw x v q) :
    ∃ a b, Limit L a b ∧ (∀ u v, Limit L u v → Ccw p u x → Ccw x v q → ¬ Ccw u a p ∧ ¬ Ccw q b v) ∧
      ∀ y, Ccw a y b → ∃ u v, (Limit L u v ∧ Ccw p u x ∧ Ccw x v q) ∧ Ccw u y v := by
  obtain ⟨u, v, some⟩ := some
  obtain ⟨F₀, _, outer⟩ := exists_filter_of_total (S := {e : β × β | Limit L e.1 e.2 ∧ Ccw p e.1 x ∧ Ccw x e.2 q})
    (fun e f => ¬ Ccw f.1 e.1 p ∧ ¬ Ccw q e.2 f.2) ⟨(u, v), some⟩
    (fun e he f hf => by by_picture [o, he.2, hf.2, he.1 _ _ (l.misses_of_limit hf.1)])
    fun e _ f hf g _ h h' => ⟨by by_picture [hf.2.1.ne₁₂, h.1, h'.1], by by_picture [hf.2.2.ne₂₃, h.2, h'.2]⟩
  obtain ⟨F, le, _, a, b, ha, hb⟩ := exists_converges₂ F₀ Prod.fst Prod.snd
  replace outer (e he) := (outer e he).filter_mono le
  refine ⟨a, b, misses_of_converges ha hb ((outer (u, v) some).mono fun _ h => h.1.1), fun u v leaf hu hv => ⟨?_, ?_⟩,
    fun y hy => ((outer (u, v) some).and (ha.ccw converges_const hb hy)).exists.elim fun e h => ⟨e.1, e.2, h.1.1, h.2⟩⟩
  · exact converges_const.not_ccw ha converges_const ((outer (u, v) ⟨leaf, hu, hv⟩).mono fun _ h => h.2.1).frequently
  · exact converges_const.not_ccw hb converges_const ((outer (u, v) ⟨leaf, hu, hv⟩).mono fun _ h => h.2.2).frequently

/-- A lamination that has a leaf within every arc has a gap, which lies between three leaves that face each other. -/
theorem exists_gap (l : IsLamination H L) (everywhere : ∀ p q, p ≠ q → ∃ u v, Limit L u v ∧ Ccw p u v ∧ Ccw p v q) :
    ∃ a z a', Ccw a z a' ∧ Limit L a a' ∧ Misses L a z ∧ Misses L z a' := by
  obtain ⟨p, q, ne⟩ := exists_pair_ne β
  obtain ⟨r, pqr⟩ := CompactCircle.dense ne.symm
  have hide {p q : β} (ne : p ≠ q) : ∃ x u v, Ccw p x q ∧ Limit L u v ∧ Ccw p u x ∧ Ccw x v q := by
    obtain ⟨u, v, leaf, hu, hv⟩ := everywhere p q ne
    obtain ⟨x, hx⟩ := CompactCircle.dense hu.ne₂₃
    exact ⟨x, u, v, by by_picture [hu, hv, hx], leaf, by by_picture [hu, hv, hx]⟩
  obtain ⟨x, u₁, v₁, hx, leaf₁, around₁⟩ := hide ne
  obtain ⟨y, u₂, v₂, hy, leaf₂, around₂⟩ := hide pqr.ne₁₂
  obtain ⟨z, u₃, v₃, hz, leaf₃, around₃⟩ := hide pqr.ne₂₃
  obtain ⟨o, hp, hq, hr⟩ : Ccw x y z ∧ Ccw z p x ∧ Ccw x q y ∧ Ccw y r z := by by_picture [pqr, hx, hy, hz]
  have widen {z p u x v q y : β} (hp : Ccw z p x) (hq : Ccw x q y) (h : Ccw p u x ∧ Ccw x v q) :
      Ccw z u x ∧ Ccw x v y := ⟨by by_picture [hp, h.1], h.2.trans hq⟩
  replace around₁ := widen hp hq around₁
  replace around₂ := widen hq hr around₂
  replace around₃ := widen hr hp around₃
  -- Take the outermost leaves around `x` and `y`. The first is the side, and the end `c` of the second is visible from
  -- it.
  obtain ⟨a', a, side, out₁, -⟩ := exists_outermost l o.rotate.rotate ⟨_, _, leaf₁, around₁⟩
  obtain ⟨b, c, next, out₂, -⟩ := exists_outermost l o ⟨_, _, leaf₂, around₂⟩
  have ends {p x q u v a b : β} (o : Ccw p x q) (h : Ccw p u x ∧ Ccw x v q) (out : ¬ Ccw u a p ∧ ¬ Ccw q b v) :
      OnArc p x a ∧ (b = q ∨ Ccw x b q) := ⟨by by_picture [h.1, out.1], by by_picture [h.2, out.2]⟩
  obtain ⟨ha', ha⟩ := ends o.rotate.rotate around₁ (out₁ _ _ leaf₁ around₁.1 around₁.2)
  obtain ⟨hb, hc⟩ := ends o around₂ (out₂ _ _ leaf₂ around₂.1 around₂.2)
  -- A leaf cuts off each of the three points, so no leaf joins one of them to the opposite arc.
  have far {x y z u v : β} (o : Ccw x y z) (leaf : Limit L u v) (h : Ccw z u x ∧ Ccw x v y) {w : β}
      (chord : Limit L x w) : Ccw z w y := by by_picture [o, h, leaf _ _ (l.misses_of_limit chord)]
  replace hc : Ccw y c z := hc.resolve_left fun e => by
    by_picture [o.ne₁₂, hb, far o.rotate.rotate leaf₃ around₃ (e ▸ next.symm)]
  replace ha : Ccw x a y := ha.resolve_left fun e => by
    by_picture [o.ne₁₃, ha', far o.rotate leaf₂ around₂ (e ▸ side.symm)]
  replace hb : Ccw x b y := hb.resolve_left fun e => by by_picture [hc, far o leaf₁ around₁ (e ▸ next)]
  -- Any other leaf that separates `c` from the first side would cut off `x` or `y` further out.
  have only {u v : β} (leaf : Limit L u v) (hu : OnArc a c u) (hv : v = a' ∨ Ccw c v a') : u = a ∧ v = a' := by
    have hv' : Ccw c v x := by by_picture [o, hc, ha', hv]
    have xu : Ccw x u c := by by_picture [o, ha, hc, hu]
    have xyc : Ccw x y c := by by_picture [o, hc]
    have hu' : Ccw x u y := by by_picture [xyc, hb, xu, hv', leaf _ _ (l.misses_of_limit next)]
    obtain h | rfl | h : Ccw y v z ∨ z = v ∨ Ccw z v x := by by_picture [o, hc, hv']
    · by_picture [o, hc, hv', h, (out₂ u v leaf hu' h).2]
    · by_picture [hu', far o.rotate.rotate leaf₃ around₃ leaf.symm]
    · have out := out₁ v u leaf.symm h hu'
      exact ⟨by by_picture [xyc, ha, hu, hu', out.2], by by_picture [o, hc, ha', hv, h, out.1]⟩
  have order : Ccw a c a' := by by_picture [o, ha, hc, ha']
  refine ⟨a, c, a', order, side.symm, ?_, ?_⟩ <;> intro u v leaf <;>
    by_picture [order, side _ _ (l.misses leaf), only (limit_of_mem leaf), only (limit_of_mem leaf).symm]

section Fixed

variable (t : IsTiling G Tile K) (l : IsLamination H L) (le : G ≤ H) (hψ : ψ ∈ H) (moves : ∀ z, Corner Tile z → ψ z ≠ z)
  (alone : ∀ γ ∈ G, ∀ z, ψ z = z → γ z = z → γ = 1)

include t l le

omit [CompactCircle β] in
/-- A small power of any class that preserves the lamination has a lift that fixes a side of a gap. -/
theorem exists_fixed_side (hφ : φ ∈ H) (normal : ∀ γ ∈ G, ∀ n : ℕ, φ ^ n * γ * (φ ^ n)⁻¹ ∈ G) (o : Ccw a z a')
    (side : Limit L a a') (free : Misses L a z) (free' : Misses L z a') : ∃ k, 0 < k ∧ k ≤ K ∧ ∃ γ ∈ G, ∃ a z a',
      Ccw a z a' ∧ Limit L a a' ∧ Misses L z a' ∧ (γ * φ ^ k) a = a ∧ (γ * φ ^ k) a' = a' := by
  obtain ⟨F, few, all⟩ := t.exists_medians
  choose r listed γ hγ median using fun n : ℕ => all _ _ _ (l.preservesOrder _ (H.pow_mem hφ n) o)
  obtain ⟨i, j, lt, hj, same⟩ : ∃ i j, i < j ∧ j ≤ K ∧ r i = r j := by
    obtain ⟨i, hi, j, hj, ne, same⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := .range (K + 1)) (t := F)
      (f := r) (by rw [Finset.card_range]; omega) fun n _ => listed n
    rw [Finset.mem_range] at hi hj
    exact (lt_or_gt_of_ne ne).elim (⟨i, j, ·, by omega, same⟩) (⟨j, i, ·, by omega, same.symm⟩)
  obtain ⟨k, rfl⟩ : ∃ k, j = k + i := ⟨j - i, by omega⟩
  have mem (n : ℕ) : γ n * φ ^ n ∈ H := H.mul_mem (le (hγ n)) (H.pow_mem hφ n)
  have ends := ends_eq (l.map_limit (mem (k + i)) side) (l.map_limit (mem i) side) (l.preservesOrder _ (mem _) o)
    (l.preservesOrder _ (mem _) o) (median (k + i)) (same ▸ median i)
  have eq : γ (k + i) * (φ ^ k * (γ i)⁻¹ * (φ ^ k)⁻¹) * φ ^ k * (γ i * φ ^ i) = γ (k + i) * φ ^ (k + i) := by
    simp [pow_add, mul_assoc]
  refine ⟨k, by omega, by omega, _, G.mul_mem (hγ (k + i)) (normal _ (G.inv_mem (hγ i)) k), _, _, _,
    l.preservesOrder _ (mem i) o, l.map_limit (mem i) side, l.map_misses (mem i) free', ?_, ?_⟩ <;>
    rw [← Perm.mul_apply, eq]
  exacts [ends.1 (l.map_misses (mem _) free) (l.map_misses (mem _) free),
    ends.2 (l.map_misses (mem _) free') (l.map_misses (mem _) free')]

/-! From here on, the lift `ψ` fixes no corner, and shares no fixed point with a non-trivial deck transformation. -/

include moves alone

/-- The points that are visible from a fixed leaf do not accumulate at its ends. Otherwise the leaf would pass two tiles
of one orbit, and a deck transformation would fix an end. -/
theorem ccw_of_visible (side : Limit L a a') (fa : ψ a = a) (fa' : ψ a' = a') {F : Filter β} [F.NeBot]
    (hc : Converges F id c) (visible : ∀ᶠ z in F, Visible L a a' z) : Ccw a c a' := by
  obtain ⟨R, -, all⟩ := t.exists_medians
  obtain ⟨⟨r, first⟩, often⟩ := frequently_exists.1 <| Eventually.frequently <| visible.mono
    (q := fun z => ∃ i : R × Prop, Visible L a a' z ∧ (Misses L a z ↔ i.2) ∧
      ∃ γ ∈ G, IsMedian Tile (γ a) (γ z) (γ a') i.1.1.1 i.1.1.2.1 i.1.1.2.2)
    fun z hz => (all _ _ _ hz.1).elim fun r h => ⟨(⟨r, h.1⟩, Misses L a z), hz, Iff.rfl, h.2⟩
  obtain ⟨z₀, hz₀, first₀, γ, hγ, median₀⟩ := often.exists
  have back {z : β} (h : IsMedian Tile (γ a) (γ z) (γ a') r.1.1 r.1.2.1 r.1.2.2) :
      IsMedian Tile a z a' (γ⁻¹ r.1.1) (γ⁻¹ r.1.2.1) (γ⁻¹ r.1.2.2) := by simpa using t.map_median (G.inv_mem hγ) h
  have : ¬ Ccw (γ⁻¹ r.1.2.1) c (γ⁻¹ r.1.1) := converges_const.not_ccw hc converges_const <| often.mono <| by
    rintro z ⟨hz, first, δ, hδ, median⟩
    have ends := ends_eq (l.map_limit (le hδ) side) (l.map_limit (le hγ) side) (t.preservesOrder δ hδ hz.1)
      (t.preservesOrder γ hγ hz₀.1) median median₀
    simp only [l.misses_iff (le hδ), l.misses_iff (le hγ)] at ends
    obtain rfl : γ = δ := inv_mul_eq_one.1 <| by
      by_cases h : Misses L a z
      · exact alone _ (G.mul_mem (G.inv_mem hγ) hδ) a fa (by simp [ends.1 h (first₀.2 (first.1 h))])
      · exact alone _ (G.mul_mem (G.inv_mem hγ) hδ) a' fa'
          (by simp [ends.2 (hz.2.resolve_left h) (hz₀.2.resolve_left (mt (first.2 ∘ first₀.1) h))])
    rw [id]
    by_picture [hz.1, (back median).fst, (back median).snd]
  have ne : γ⁻¹ r.1.1 ≠ a := fun e => moves a (e ▸ ⟨_, _, (back median₀).tile⟩) fa
  by_picture [hz₀.1, (back median₀).fst, (back median₀).snd, ne, this]

include hψ

/-- An invariant set of visible points begins at a fixed point, which is not an end of the leaf. -/
theorem exists_first_visible (side : Limit L a a') (fa : ψ a = a) (fa' : ψ a' = a') {S : Set β} (ne : S.Nonempty)
    (visible : ∀ z ∈ S, Visible L a a' z) (invariant : ∀ z, ψ z ∈ S ↔ z ∈ S) :
    ∃ c, Ccw a c a' ∧ ψ c = c ∧ (∀ z ∈ S, ¬ Ccw a z c) ∧ ((∀ z ∈ S, Misses L z a') → Misses L c a') := by
  obtain ⟨F, c, _, hc, mem, low⟩ := exists_infimum (a := a) ne fun h => (visible a h).1.ne₁₂ rfl
  exact ⟨c, ccw_of_visible t l le moves alone side fa fa' hc (mem.mono visible),
    apply_infimum (l.preservesOrder ψ hψ) fa invariant hc mem fun s hs => (low s hs).1, fun s hs => (low s hs).1,
    fun h => misses_of_converges hc converges_const (mem.mono h)⟩

/-- Beyond a fixed leaf there is a fixed point. -/
theorem exists_fixed_beyond (side : Limit L a a') (ne : a ≠ a') (fa : ψ a = a) (fa' : ψ a' = a') :
    ∃ c, Ccw a c a' ∧ ψ c = c := by
  have keeps := l.preservesOrder ψ hψ
  have invariant (z : β) : Visible L (ψ a) (ψ a') (ψ z) ↔ Visible L a a' z := by
    simp only [Visible, keeps.ccw_iff, l.misses_iff hψ]
  rw [fa, fa'] at invariant
  by_cases some : ∃ z, Visible L a a' z
  · exact (exists_first_visible t l le hψ moves alone side fa fa' some (fun _ => id) invariant).imp
      fun _ h => ⟨h.1, h.2.1⟩
  -- If nothing is visible, then leaves converge to this one. They do not cross their images.
  have inside {z : β} (h : Ccw a z a') : Ccw a (ψ z) a' := by simpa only [fa, fa'] using keeps h
  have covered {z : β} (hz : Ccw a z a') : ∃ u v, Limit L u v ∧ Ccw a u z ∧ Ccw z v a' := by
    by_contra none
    refine some ⟨z, hz, .inl fun u v leaf crosses => ?_⟩
    have limit := limit_of_mem leaf
    have half {u v : β} (limit : Limit L u v) (h : Ccw a u z ∧ Ccw z v a) : False := by
      obtain rfl | hv : v = a' ∨ Ccw z v a' := by by_picture [hz, h, side _ _ (l.misses_of_limit limit)]
      exacts [some ⟨u, h.1.trans hz, .inr (l.misses_of_limit limit)⟩, none ⟨u, v, limit, h.1, hv⟩]
    exact crosses.elim (half limit) (half limit.symm)
  obtain ⟨z, hz⟩ := CompactCircle.dense ne
  obtain ⟨U, V, outer, out, near⟩ := exists_outermost l hz (covered hz)
  obtain ⟨u, v, leaf, hu, hv⟩ := covered hz
  have hU : OnArc a z U := by by_picture [hu, (out u v leaf hu hv).1]
  have hV : V = a' ∨ Ccw z V a' := by by_picture [hv, (out u v leaf hu hv).2]
  obtain rfl : U = a := hU.resolve_right fun hU => by
    obtain ⟨u, v, leaf, hu, hv⟩ := covered (hU.trans hz)
    exact (out u v leaf (hu.trans hU)
      (by by_picture [hz, hU, hV, hu, hv, outer _ _ (l.misses_of_limit leaf)])).1 hu.rotate
  obtain rfl : V = a' := hV.resolve_right fun hV => some ⟨V, by by_picture [hz, hV], .inl (l.misses_of_limit outer)⟩
  obtain ⟨u, v, ⟨leaf, hu, hv⟩, both⟩ := near _ (inside hz)
  obtain ⟨h₁, h₂, h₃⟩ : Ccw U u v ∧ Ccw U v V ∧ Ccw u z v := by by_picture [hz, hu, hv]
  by_contra none
  have moving (c : β) (hc : ¬ Ccw v c u) : ψ c ≠ c := fun fixed => none ⟨c, by by_picture [h₁, h₂, hc], fixed⟩
  by_picture [h₁, both, fa ▸ keeps h₁, keeps h₃, leaf _ _ (l.misses_of_limit (l.map_limit hψ leaf)),
    ccw_apply_iff_of_not_fixed keeps fa h₁ moving, moving u not_ccw_self_right, moving v not_ccw_self_left]

/-- The next side of the gap is fixed too. -/
theorem exists_next_side (side : Limit L a a') (fa : ψ a = a) (fa' : ψ a' = a') (o : Ccw a z a')
    (free : Misses L z a') : ∃ c, Ccw a c a' ∧ ¬ Ccw a z c ∧ ψ c = c ∧ Limit L a c := by
  have invariant (z : β) : Ccw (ψ a) (ψ z) (ψ a') ∧ Misses L (ψ z) (ψ a') ↔ Ccw a z a' ∧ Misses L z a' := by
    simp only [(l.preservesOrder ψ hψ).ccw_iff, l.misses_iff hψ]
  rw [fa, fa'] at invariant
  obtain ⟨c, hc, fixed, first, closed⟩ := exists_first_visible t l le hψ moves alone side fa fa'
    (S := {z | Ccw a z a' ∧ Misses L z a'}) ⟨z, o, free⟩ (fun _ h => ⟨h.1, .inr h.2⟩) invariant
  have half {u v : β} (free : Misses L u v) (h : Ccw a u c ∧ Ccw c v a) : False := by
    have hv : v = a' ∨ Ccw c v a' := by by_picture [hc, h, side _ _ free]
    refine first u ⟨h.1.trans hc, fun x y leaf crosses => ?_⟩ h.1
    by_picture [hc, h.1, hv, crosses, free x y leaf, closed (fun _ => And.right) x y leaf,
      l.misses_of_limit side x y leaf]
  exact ⟨c, hc, first z ⟨o, free⟩, fixed, fun u v free crosses => crosses.elim (half free) (half free.symm)⟩

/-- A lift that fixes a side of a gap has six fixed points. -/
theorem exists_six_fixed (side : Limit L a a') (fa : ψ a = a) (fa' : ψ a' = a') (o : Ccw a z a')
    (free : Misses L z a') :
    ∃ a a' b b' c c', (Ccw a b c ∧ Ccw a a' b ∧ Ccw b b' c ∧ Ccw c c' a) ∧ ∀ z ∈ [a, a', b, b', c, c'], ψ z = z := by
  obtain ⟨b, hb, -, fb, second⟩ := exists_next_side t l le hψ moves alone side fa fa' o free
  obtain ⟨c, hc, before, fc, third⟩ :=
    exists_next_side t l le hψ moves alone second.symm fb fa hb.rotate (l.misses_of_limit side.symm)
  obtain ⟨x, hx, fx⟩ := exists_fixed_beyond t l le hψ moves alone second hb.ne₁₂ fa fb
  obtain ⟨y, hy, fy⟩ := exists_fixed_beyond t l le hψ moves alone third hc.ne₁₂ fb fc
  obtain ⟨z, hz, fz⟩ := exists_fixed_beyond t l le hψ moves alone side.symm hb.ne₁₃.symm fa' fa
  exact ⟨a, x, b, y, a', z, ⟨hb, hx, by by_picture [hb, hc, before, hy], hz⟩, by simp [fa, fx, fb, fy, fa', fz]⟩

end Fixed

end MappingClasses.Singular
